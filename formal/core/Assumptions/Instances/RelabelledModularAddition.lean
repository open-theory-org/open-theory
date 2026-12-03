import Assumptions.Task
import Assumptions.Population
import Assumptions.Sampling
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic

/-! # Instance: relabelled modular addition

Modular addition modulo `p` composed with an unknown token permutation `π ∈ Equiv.Perm (ZMod p)`:
`relabelTarget π (a, b) = π (π.symm a + π.symm b)`.

This module establishes the combinatorial and group-theoretic foundation (`M3-A1`):

* Every `relabelTarget π` satisfies the abelian group axioms (commutativity, associativity,
  identity `π 0`, inverses, and Latin-square row/column bijectivity).
* **Exact Orbit–Stabilizer Theorem:** `relabelTarget π₁ = relabelTarget π₂` if and only if
  `π₂.symm ∘ π₁` is multiplication by a unit `u : (ZMod p)ˣ` (`relabelTarget_eq_iff`). The
  stabilizer subgroup of `relabelTarget 1` is canonically isomorphic to both `(ZMod p)ˣ` and
  `AddAut (ZMod p)`, of cardinality `Nat.totient p`.
* **Exact class cardinality:** `Nat.card (hypothesisClass p) = p.factorial / Nat.totient p`,
  specializing for prime `p` to `p * (p - 2).factorial`.
* **Non-identifiability vs. relational identifiability:** for every `p ≥ 3`, the permutation `π`
  itself is not identifiable (`not_identifiable_perm`, witnessed by `1` vs `Equiv.neg (ZMod p)`),
  while the operation `relabelTarget π` (equivalently `π` up to `(ZMod p)ˣ` scaling, formalized via
  `IdentifiableUpTo`) is distributionally identifiable under `WithoutReplacement` for `1 ≤ n ≤ p²`,
  and is uniquely determined in fixed design by any `p - 1` entries of a single generator row
  (`row_punctured_identifies_relabelTarget_of_isUnit`, `row_nonIdentity_identifies_relabelTarget_prime`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Assumptions.Instances.RelabelledModularAddition

section Core

variable {p : ℕ} [NeZero p]

/-- Relabelled modular addition: apply `π.symm`, add in `ZMod p`, and relabel back by `π`. -/
def relabelTarget (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) : ZMod p :=
  π (π.symm x.1 + π.symm x.2)

/-- The noiseless task kernel for `relabelTarget π`. -/
def relabelTask (π : Equiv.Perm (ZMod p)) : Kernel (ZMod p × ZMod p) (ZMod p) :=
  Kernel.deterministic (relabelTarget π) (measurable_of_countable _)

instance instIsMarkovKernelRelabelTask (π : Equiv.Perm (ZMod p)) :
    IsMarkovKernel (relabelTask π) := by
  unfold relabelTask
  infer_instance

theorem relabelTask_deterministic (π : Equiv.Perm (ZMod p)) :
    Task.Deterministic (relabelTask π) (relabelTarget π) :=
  fun x => Kernel.deterministic_apply _ x

/-- Two relabelled tasks agree as Markov kernels iff their target functions agree. -/
theorem relabelTask_eq_iff {π₁ π₂ : Equiv.Perm (ZMod p)} :
    relabelTask π₁ = relabelTask π₂ ↔ relabelTarget π₁ = relabelTarget π₂ := by
  constructor
  · intro h
    funext x
    have hx : Measure.dirac (relabelTarget π₁ x) = Measure.dirac (relabelTarget π₂ x) := by
      have h1 := congrArg (fun κ : Kernel (ZMod p × ZMod p) (ZMod p) => κ x) h
      simpa [relabelTask, Kernel.deterministic_apply] using h1
    have h2 := congrArg (fun μ : Measure (ZMod p) => μ {relabelTarget π₁ x}) hx
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h2
    by_contra hne
    simp [Ne.symm hne] at h2
  · intro h
    simp [relabelTask, h]

/-- The hypothesis class of all relabelled modular addition operations on `ZMod p`. -/
def hypothesisClass (p : ℕ) [NeZero p] : Set (ZMod p × ZMod p → ZMod p) :=
  Set.range (relabelTarget (p := p))

/-- The learning-problem region for relabelled modular addition with uniform population,
unknown permutation `π`, and `n` training pairs drawn without replacement. -/
def region (p : ℕ) [NeZero p] (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Region (ZMod p × ZMod p) (ZMod p) O Θ U n :=
  {s | Population.Uniform s.population ∧
    ∃ π : Equiv.Perm (ZMod p), s.task = relabelTask π ∧
      Sampling.WithoutReplacement (relabelTask π) s.sampling}

/-! ## Group-law axioms for every relabelling `π` -/

omit [NeZero p] in
theorem relabelTarget_one :
    relabelTarget (1 : Equiv.Perm (ZMod p)) = fun x => x.1 + x.2 := by
  funext x
  rfl

omit [NeZero p] in
theorem relabelTarget_mul (σ π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) :
    relabelTarget (σ * π) x = σ (relabelTarget π (σ.symm x.1, σ.symm x.2)) := by
  rfl

omit [NeZero p] in
theorem relabelTarget_comm (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    relabelTarget π (a, b) = relabelTarget π (b, a) := by
  simp [relabelTarget, add_comm]

omit [NeZero p] in
theorem relabelTarget_assoc (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    relabelTarget π (relabelTarget π (a, b), c) =
      relabelTarget π (a, relabelTarget π (b, c)) := by
  simp [relabelTarget, add_assoc]

omit [NeZero p] in
theorem relabelTarget_zero_left (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    relabelTarget π (π 0, a) = a := by
  simp [relabelTarget]

omit [NeZero p] in
theorem relabelTarget_zero_right (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    relabelTarget π (a, π 0) = a := by
  simp [relabelTarget]

omit [NeZero p] in
theorem relabelTarget_inv_right (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    relabelTarget π (a, π (-π.symm a)) = π 0 := by
  simp [relabelTarget]

omit [NeZero p] in
theorem relabelTarget_left_cancel (π : Equiv.Perm (ZMod p)) (a b c : ZMod p)
    (h : relabelTarget π (a, b) = relabelTarget π (a, c)) : b = c := by
  have h1 : π.symm a + π.symm b = π.symm a + π.symm c := π.injective h
  exact π.symm.injective (add_left_cancel h1)

omit [NeZero p] in
theorem relabelTarget_right_cancel (π : Equiv.Perm (ZMod p)) (a b c : ZMod p)
    (h : relabelTarget π (a, c) = relabelTarget π (b, c)) : a = b := by
  have h1 : π.symm a + π.symm c = π.symm b + π.symm c := π.injective h
  exact π.symm.injective (add_right_cancel h1)

theorem relabelTarget_row_bijective (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    Function.Bijective (fun b => relabelTarget π (a, b)) :=
  (Finite.injective_iff_bijective).mp (fun b c h => relabelTarget_left_cancel π a b c h)

theorem relabelTarget_col_bijective (π : Equiv.Perm (ZMod p)) (b : ZMod p) :
    Function.Bijective (fun a => relabelTarget π (a, b)) :=
  (Finite.injective_iff_bijective).mp (fun a a' h => relabelTarget_right_cancel π a a' b h)

/-! ## Exact Orbit–Stabilizer Theorem (`M3-A1`) -/

/-- Multiplication by a unit `u : (ZMod p)ˣ` as a permutation of `ZMod p`. -/
def unitMulPerm (u : (ZMod p)ˣ) : Equiv.Perm (ZMod p) where
  toFun x := u.val * x
  invFun x := u.inv * x
  left_inv x := by dsimp only; rw [← mul_assoc, u.inv_val, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, u.val_inv, one_mul]

omit [NeZero p] in
@[simp] theorem unitMulPerm_apply (u : (ZMod p)ˣ) (x : ZMod p) :
    unitMulPerm u x = u.val * x := rfl

omit [NeZero p] in
@[simp] theorem unitMulPerm_symm_apply (u : (ZMod p)ˣ) (x : ZMod p) :
    (unitMulPerm u).symm x = u.inv * x := rfl

omit [NeZero p] in
theorem unitMulPerm_injective : Function.Injective (unitMulPerm (p := p)) := by
  intro u v h
  have h1 : u.val * 1 = v.val * 1 := congrArg (fun σ : Equiv.Perm (ZMod p) => σ 1) h
  exact Units.ext (by simpa using h1)

/-- Scaling equivalence relation on `Equiv.Perm (ZMod p)`: `π₂.symm ∘ π₁` is multiplication
by a unit in `(ZMod p)ˣ`. -/
def permEquiv (π₁ π₂ : Equiv.Perm (ZMod p)) : Prop :=
  ∃ u : (ZMod p)ˣ, ∀ x : ZMod p, π₂.symm (π₁ x) = u.val * x

omit [NeZero p] in
theorem permEquiv_refl (π : Equiv.Perm (ZMod p)) : permEquiv π π :=
  ⟨1, fun x => by simp⟩

omit [NeZero p] in
theorem permEquiv_symm {π₁ π₂ : Equiv.Perm (ZMod p)} (h : permEquiv π₁ π₂) :
    permEquiv π₂ π₁ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, fun x => ?_⟩
  have h1 := hu (π₁.symm (π₂ x))
  rw [π₁.apply_symm_apply, π₂.symm_apply_apply] at h1
  calc π₁.symm (π₂ x) = (u⁻¹).val * (u.val * π₁.symm (π₂ x)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (u⁻¹).val * x := by rw [← h1]

omit [NeZero p] in
theorem permEquiv_trans {π₁ π₂ π₃ : Equiv.Perm (ZMod p)}
    (h₁₂ : permEquiv π₁ π₂) (h₂₃ : permEquiv π₂ π₃) : permEquiv π₁ π₃ := by
  obtain ⟨u, hu⟩ := h₁₂
  obtain ⟨v, hv⟩ := h₂₃
  refine ⟨v * u, fun x => ?_⟩
  have h1 := hv (π₂.symm (π₁ x))
  rw [π₂.apply_symm_apply, hu x] at h1
  simpa [Units.val_mul, mul_assoc] using h1

/-- Any additive map `φ : ZMod p → ZMod p` satisfies `φ x = φ 1 * x`. -/
private theorem add_map_eq_mul_one {φ : ZMod p → ZMod p}
    (hadd : ∀ x y : ZMod p, φ (x + y) = φ x + φ y) (x : ZMod p) :
    φ x = φ 1 * x := by
  have h0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (φ 0)).symm)
  have hnat : ∀ n : ℕ, φ (n : ZMod p) = (n : ZMod p) * φ 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, hadd, ih, add_mul, one_mul]
  have hx := hnat x.val
  rw [ZMod.natCast_zmod_val] at hx
  rw [hx, mul_comm]

/-- **Orbit–Stabilizer equivalence (`M3-A1`):** two relabellings induce the same operation on
`ZMod p × ZMod p` if and only if they differ on the right by multiplication by a unit
`u : (ZMod p)ˣ`. -/
theorem relabelTarget_eq_iff (π₁ π₂ : Equiv.Perm (ZMod p)) :
    relabelTarget π₁ = relabelTarget π₂ ↔
      ∃ u : (ZMod p)ˣ, ∀ x : ZMod p, π₂.symm (π₁ x) = u.val * x := by
  constructor
  · intro h
    let φ : Equiv.Perm (ZMod p) := π₂.symm * π₁
    have hadd : ∀ x y : ZMod p, φ (x + y) = φ x + φ y := by
      intro x y
      have hxy := congrFun h (π₁ x, π₁ y)
      simp only [relabelTarget, Equiv.symm_apply_apply] at hxy
      have hxy' := congrArg π₂.symm hxy
      simpa [φ, Equiv.Perm.mul_apply] using hxy'
    have hlin : ∀ x : ZMod p, φ x = φ 1 * x := add_map_eq_mul_one hadd
    obtain ⟨v, hv⟩ := φ.surjective 1
    have hmul : φ 1 * v = 1 := by rw [← hlin v, hv]
    let u : (ZMod p)ˣ := ⟨φ 1, v, hmul, by rw [mul_comm]; exact hmul⟩
    exact ⟨u, fun x => by simpa [u, φ, Equiv.Perm.mul_apply] using hlin x⟩
  · rintro ⟨u, hu⟩
    funext x
    rcases x with ⟨a, b⟩
    have ha : π₂.symm a = u.val * π₁.symm a := by
      simpa using hu (π₁.symm a)
    have hb : π₂.symm b = u.val * π₁.symm b := by
      simpa using hu (π₁.symm b)
    have hab : π₂.symm (π₁ (π₁.symm a + π₁.symm b)) =
        u.val * (π₁.symm a + π₁.symm b) := hu _
    apply π₂.symm.injective
    simp only [relabelTarget, Equiv.symm_apply_apply]
    rw [ha, hb, hab, mul_add]

theorem relabelTarget_eq_one_iff (σ : Equiv.Perm (ZMod p)) :
    relabelTarget σ = relabelTarget 1 ↔ ∃ u : (ZMod p)ˣ, σ = unitMulPerm u := by
  rw [relabelTarget_eq_iff σ 1]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, Equiv.ext fun x => ?_⟩
    exact hu x
  · rintro ⟨u, rfl⟩
    exact ⟨u, fun x => rfl⟩

/-- The stabilizer subgroup of `relabelTarget 1` inside `Equiv.Perm (ZMod p)`. -/
def relabelTargetStabilizer (p : ℕ) [NeZero p] : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := {σ | relabelTarget σ = relabelTarget 1}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    rw [Set.mem_ofPred_eq, relabelTarget_eq_one_iff] at hσ hτ ⊢
    obtain ⟨u, rfl⟩ := hσ
    obtain ⟨v, rfl⟩ := hτ
    refine ⟨u * v, Equiv.ext fun x => ?_⟩
    simp [Equiv.Perm.mul_apply, mul_assoc]
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq, relabelTarget_eq_one_iff] at hσ ⊢
    obtain ⟨u, rfl⟩ := hσ
    refine ⟨u⁻¹, Equiv.ext fun x => ?_⟩
    change (unitMulPerm u).symm x = (u⁻¹).val * x
    simp

/-- Canonical group isomorphism between the stabilizer of `relabelTarget 1` and `(ZMod p)ˣ`. -/
def stabilizerEquivUnits (p : ℕ) [NeZero p] :
    relabelTargetStabilizer p ≃* (ZMod p)ˣ :=
  (MulEquiv.ofBijective
    ({ toFun := fun u : (ZMod p)ˣ =>
          ⟨unitMulPerm u, (relabelTarget_eq_one_iff (unitMulPerm u)).mpr ⟨u, rfl⟩⟩
       map_one' := by
         ext x
         simp
       map_mul' := fun u v => by
         ext x
         simp [Equiv.Perm.mul_apply, mul_assoc] } :
      (ZMod p)ˣ →* relabelTargetStabilizer p)
    ⟨fun u v h => unitMulPerm_injective (congrArg Subtype.val h),
     fun ⟨σ, hσ⟩ => by
       obtain ⟨u, hu⟩ := (relabelTarget_eq_one_iff σ).mp hσ
       exact ⟨u, Subtype.ext hu.symm⟩⟩).symm

/-- Canonical group isomorphism between the stabilizer of `relabelTarget 1` and
`Multiplicative (AddAut (ZMod p))`. -/
def stabilizerEquivAddAut (p : ℕ) [NeZero p] :
    relabelTargetStabilizer p ≃* Multiplicative (AddAut (ZMod p)) where
  toFun σ := Multiplicative.ofAdd
    { toEquiv := σ.1
      map_add' := fun x y => by
        obtain ⟨u, hu⟩ := (relabelTarget_eq_one_iff σ.1).mp σ.2
        rw [hu]
        simp [mul_add] }
  invFun φ :=
    ⟨(Multiplicative.toAdd φ).toEquiv, by
      funext x
      rcases x with ⟨a, b⟩
      simp only [relabelTarget]
      have h : (Multiplicative.toAdd φ) ((Multiplicative.toAdd φ).symm a +
          (Multiplicative.toAdd φ).symm b) = a + b := by
        rw [map_add, (Multiplicative.toAdd φ).apply_symm_apply,
          (Multiplicative.toAdd φ).apply_symm_apply]
      exact h⟩
  left_inv σ := by
    ext x
    rfl
  right_inv φ := by
    apply Multiplicative.toAdd.injective
    ext x
    rfl
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    ext x
    rfl

theorem card_stabilizer (p : ℕ) [NeZero p] :
    Fintype.card (relabelTargetStabilizer p) = Nat.totient p := by
  rw [Fintype.card_congr (stabilizerEquivUnits p).toEquiv, ZMod.card_units_eq_totient]

/-- Every fiber of `relabelTarget` has exact cardinality `Nat.totient p`. -/
theorem card_fiber_relabelTarget (π : Equiv.Perm (ZMod p)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (ZMod p) => relabelTarget σ = relabelTarget π)).card =
      Nat.totient p := by
  rw [← ZMod.card_units_eq_totient]
  symm
  refine Finset.card_bij (fun (u : (ZMod p)ˣ) _ => π * unitMulPerm u) ?_ ?_ ?_
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [relabelTarget_eq_iff]
    refine ⟨u, fun x => ?_⟩
    simp [Equiv.Perm.mul_apply]
  · intro u _ v _ h
    have hmul : unitMulPerm u = unitMulPerm v := mul_left_cancel h
    exact unitMulPerm_injective hmul
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨u, hu⟩ := (relabelTarget_eq_iff σ π).mp hσ.2
    refine ⟨u, Finset.mem_univ _, Equiv.ext fun x => ?_⟩
    have hx := hu x
    apply π.symm.injective
    simpa [Equiv.Perm.mul_apply] using hx.symm

/-- Exact orbit-stabilizer product identity:
`Fintype.card {f // f ∈ hypothesisClass p} * Nat.totient p = p.factorial`. -/
theorem card_hypothesisClass_mul_totient (p : ℕ) [NeZero p] :
    Fintype.card {f // f ∈ hypothesisClass p} * Nat.totient p = p.factorial := by
  have himg : (Finset.univ.image (relabelTarget (p := p))).card =
      Fintype.card {f // f ∈ hypothesisClass p} := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp [hypothesisClass, Set.mem_range]
  have hfib : (Finset.univ : Finset (Equiv.Perm (ZMod p))).card =
      ∑ f ∈ Finset.univ.image (relabelTarget (p := p)),
        (Finset.univ.filter (fun σ : Equiv.Perm (ZMod p) => relabelTarget σ = f)).card :=
    Finset.card_eq_sum_card_image (relabelTarget (p := p)) Finset.univ
  have hsum : ∑ f ∈ Finset.univ.image (relabelTarget (p := p)),
        (Finset.univ.filter (fun σ : Equiv.Perm (ZMod p) => relabelTarget σ = f)).card =
      (Finset.univ.image (relabelTarget (p := p))).card * Nat.totient p := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp hf
    exact card_fiber_relabelTarget π
  have hperm : (Finset.univ : Finset (Equiv.Perm (ZMod p))).card = p.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, ZMod.card]
  rw [← himg, ← hsum, ← hfib, hperm]

/-- **Exact cardinality of `hypothesisClass p` (`M3-A1`):**
`Fintype.card {f // f ∈ hypothesisClass p} = p.factorial / Nat.totient p`. -/
theorem fintypeCard_hypothesisClass (p : ℕ) [NeZero p] :
    Fintype.card {f // f ∈ hypothesisClass p} = p.factorial / Nat.totient p := by
  have hpos : 0 < Nat.totient p := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [← card_hypothesisClass_mul_totient p, Nat.mul_div_cancel _ hpos]

/-- `Nat.card` form of `fintypeCard_hypothesisClass`. -/
theorem card_hypothesisClass (p : ℕ) [NeZero p] :
    Nat.card (hypothesisClass p) = p.factorial / Nat.totient p := by
  rw [Nat.card_eq_fintype_card, fintypeCard_hypothesisClass p]

/-- **Prime specialization (`M3-A1`):** for prime `p`,
`Nat.card (hypothesisClass p) = p * (p - 2).factorial`. -/
theorem card_hypothesisClass_prime (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Nat.card (hypothesisClass p) = p * (p - 2).factorial := by
  have hprime : Nat.Prime p := hp.out
  have hp2 : 2 ≤ p := hprime.two_le
  have htot : Nat.totient p = p - 1 := Nat.totient_prime hprime
  have hpos : 0 < p - 1 := by omega
  have hfac : p.factorial = (p * (p - 2).factorial) * (p - 1) := by
    have h1 : p = (p - 1) + 1 := by omega
    have h2 : p - 1 = (p - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    ring
  rw [card_hypothesisClass p, htot, hfac, Nat.mul_div_cancel _ hpos]

/-! ## Non-identifiability of `π` for `p ≥ 3` and relational identifiability `IdentifiableUpTo` -/

/-- **Non-identifiability of the permutation `π` for every `p ≥ 3` (`M3-A1`):**
`1` and `Equiv.neg (ZMod p)` are distinct permutations that induce the exact same target function
and exact same noiseless Markov task kernel. -/
theorem not_identifiable_perm (p : ℕ) [NeZero p] (hp : 3 ≤ p) :
    ∃ π₁ π₂ : Equiv.Perm (ZMod p),
      π₁ ≠ π₂ ∧ relabelTarget π₁ = relabelTarget π₂ ∧ relabelTask π₁ = relabelTask π₂ := by
  refine ⟨1, Equiv.neg (ZMod p), ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : ZMod p) = -(1 : ZMod p) := by
      have := congrArg (fun σ : Equiv.Perm (ZMod p) => σ 1) h
      simpa using this
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by conv_rhs => rw [← h1]
        _ = 0 := add_neg_cancel 1
    have hval : ((2 : ℕ) : ZMod p).val = 0 := by
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
      rw [h2', ZMod.val_zero]
    have h2lt : 2 < p := by omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2lt] at hval
    omega
  · funext x
    rw [relabelTarget_one]
    simp [relabelTarget, add_comm]
  · rw [relabelTask_eq_iff]
    funext x
    rw [relabelTarget_one]
    simp [relabelTarget, add_comm]

/-- Relational identifiability: on a region `R`, equality of dataset laws implies the targets
are related by `rel`. -/
def IdentifiableUpTo {X Y O Θ U α : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (R : Region X Y O Θ U n)
    (target : Setting X Y O Θ U n → α) (rel : α → α → Prop) : Prop :=
  ∀ s ∈ R, ∀ s' ∈ R, s.sampling = s'.sampling → rel (target s) (target s')

private theorem labelled_relabelTask_eq_dirac {n : ℕ} (π : Equiv.Perm (ZMod p))
    (x : Fin n → ZMod p × ZMod p) :
    Sampling.labelled (relabelTask π) x =
      Measure.dirac (fun i => (x i, relabelTarget π (x i))) := by
  unfold Sampling.labelled
  have hcoord : ∀ i : Fin n,
      (relabelTask π (x i)).map (Prod.mk (x i)) =
        Measure.dirac (x i, relabelTarget π (x i)) := by
    intro i
    rw [relabelTask_deterministic π (x i),
      Measure.map_dirac' (f := Prod.mk (x i)) measurable_prodMk_left]
  simp_rw [hcoord]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (.univ_pi hs)]
  simp only [Set.indicator_apply, Set.mem_univ_pi, Pi.one_apply]
  by_cases hmem : ∀ i : Fin n, (x i, relabelTarget π (x i)) ∈ s i
  · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
    push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

/-- **Distributional identifiability under `WithoutReplacement` (`M3-A1`):** for `1 ≤ n ≤ p²`,
two settings in `region p O Θ U n` with the same dataset law have the exact same task kernel
`s.task = s'.task`. -/
theorem identifiable_task_region {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    IdentifiableUpTo (region p O Θ U n) (fun s => s.task) Eq := by
  rintro s ⟨_, π₁, htask₁, hsamp₁⟩ s' ⟨_, π₂, htask₂, hsamp₂⟩ hEq
  dsimp only
  rw [htask₁, htask₂, relabelTask_eq_iff]
  funext x₀
  have hcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have h0lt : 0 < n := by omega
  have h0ltN : 0 < p * p := lt_of_lt_of_le h0lt hn2
  let e : (ZMod p × ZMod p) ≃ Fin (p * p) := Fintype.equivFinOfCardEq hcard
  let e' : (ZMod p × ZMod p) ≃ Fin (p * p) := e.trans (Equiv.swap (e x₀) ⟨0, h0ltN⟩)
  let x : Fin n → ZMod p × ZMod p :=
    fun i => e'.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn2⟩
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h1 := e'.symm.injective hij
    exact Fin.ext (Fin.mk.inj h1)
  have hx0 : x ⟨0, h0lt⟩ = x₀ := by
    dsimp only [x, e']
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.symm_apply_apply]
  let A : Set (Fin n → (ZMod p × ZMod p) × ZMod p) :=
    {d | d ⟨0, h0lt⟩ = (x₀, relabelTarget π₁ x₀)}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  unfold Sampling.WithoutReplacement at hsamp₁ hsamp₂
  have hpos : s.sampling A ≠ 0 := by
    rw [hsamp₁]
    rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
    have hterm : (uniformOn {y : Fin n → ZMod p × ZMod p | Function.Injective y}) {x} ≠ 0 := by
      rw [Ne, uniformOn_eq_zero_iff (Set.toFinite _)]
      intro hdisj
      have hmem : x ∈ ({y : Fin n → ZMod p × ZMod p | Function.Injective y} ∩ {x}) :=
        ⟨hx_inj, Set.mem_singleton x⟩
      rw [hdisj] at hmem
      exact hmem
    have hle :
        (uniformOn {y : Fin n → ZMod p × ZMod p | Function.Injective y}) {x} ≤
          ∫⁻ y, Sampling.labelled (relabelTask π₁) y A
            ∂uniformOn {y : Fin n → ZMod p × ZMod p | Function.Injective y} := by
      calc (uniformOn {y : Fin n → ZMod p × ZMod p | Function.Injective y}) {x}
          = ∫⁻ y, ({x} : Set (Fin n → ZMod p × ZMod p)).indicator 1 y
              ∂uniformOn {y : Fin n → ZMod p × ZMod p | Function.Injective y} := by
            rw [lintegral_indicator_one (measurableSet_singleton x)]
        _ ≤ ∫⁻ y, Sampling.labelled (relabelTask π₁) y A
              ∂uniformOn {y : Fin n → ZMod p × ZMod p | Function.Injective y} := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y = x
            · subst hy
              rw [Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply,
                labelled_relabelTask_eq_dirac, Measure.dirac_apply' _ hA,
                Set.indicator_of_mem (by simp [A, hx0]), Pi.one_apply]
            · rw [Set.indicator_of_notMem (by simp [hy])]
              exact zero_le
    intro hzero
    rw [hzero] at hle
    exact hterm (le_antisymm hle zero_le)
  by_contra hne
  have hzero : s'.sampling A = 0 := by
    rw [hsamp₂, Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
    refine (lintegral_eq_zero_iff (measurable_of_countable _)).mpr ?_
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only
    have hnotmem : (fun i => (y i, relabelTarget π₂ (y i))) ∉ A := by
      intro hmem
      simp only [A, Set.mem_ofPred_eq, Prod.mk.injEq] at hmem
      exact hne (hmem.1 ▸ hmem.2).symm
    rw [labelled_relabelTask_eq_dirac, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hnotmem]
    rfl
  rw [hEq] at hpos
  exact hpos hzero

/-- **Relational identifiability of `π` up to `(ZMod p)ˣ` scaling (`M3-A1`):**
under `WithoutReplacement` with `1 ≤ n ≤ p²`, equal dataset laws identify the relabelling
permutation up to `permEquiv`. -/
theorem identifiableUpTo_perm_region {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p)
    {s s' : Setting (ZMod p × ZMod p) (ZMod p) O Θ U n}
    (hs : s ∈ region p O Θ U n) (hs' : s' ∈ region p O Θ U n)
    {π₁ π₂ : Equiv.Perm (ZMod p)} (ht₁ : s.task = relabelTask π₁) (ht₂ : s'.task = relabelTask π₂)
    (hEq : s.sampling = s'.sampling) : permEquiv π₁ π₂ := by
  have htask : s.task = s'.task := identifiable_task_region hn1 hn2 s hs s' hs' hEq
  rw [ht₁, ht₂, relabelTask_eq_iff, relabelTarget_eq_iff] at htask
  exact htask

/-! ## Fixed-design row identifiability (`M3-A1`) -/

/-- **Single generator row identifiability:** if `a` is a generator of the relabelled cyclic
group (`IsUnit (π₁.symm a)`), knowing the entire row `b ↦ relabelTarget π₁ (a, b)` uniquely
determines `relabelTarget π₁` on all of `ZMod p × ZMod p`. -/
theorem row_identifies_relabelTarget_of_isUnit {π₁ π₂ : Equiv.Perm (ZMod p)} {a : ZMod p}
    (hu : IsUnit (π₁.symm a))
    (hrow : ∀ b : ZMod p, relabelTarget π₁ (a, b) = relabelTarget π₂ (a, b)) :
    relabelTarget π₁ = relabelTarget π₂ := by
  obtain ⟨g, hg⟩ := hu
  let φ : Equiv.Perm (ZMod p) := π₂.symm * π₁
  have hstep : ∀ x : ZMod p, φ (g.val + x) = φ g.val + φ x := by
    intro x
    have h1 := hrow (π₁ x)
    simp only [relabelTarget, Equiv.symm_apply_apply] at h1
    have h2 := congrArg π₂.symm h1
    simp only [Equiv.symm_apply_apply] at h2
    have hga : π₁.symm a = g.val := hg.symm
    have hga2 : π₂.symm a = φ g.val := by
      simp [φ, Equiv.Perm.mul_apply, ← hga]
    rw [hga, hga2] at h2
    simpa [φ, Equiv.Perm.mul_apply] using h2
  have h0 : φ 0 = 0 := by
    have h := hstep 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (φ g.val)).symm)
  have hnat : ∀ k : ℕ, φ ((k : ZMod p) * g.val) = (k : ZMod p) * φ g.val := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((m : ZMod p) * g.val) g.val, hstep, ih,
        add_mul, one_mul, add_comm]
  have hlin : ∀ z : ZMod p, φ z = (φ g.val * g.inv) * z := by
    intro z
    have hdecomp : ((z * g.inv).val : ZMod p) * g.val = z := by
      rw [ZMod.natCast_zmod_val, mul_assoc, g.inv_val, mul_one]
    have h1 := hnat (z * g.inv).val
    rw [hdecomp, ZMod.natCast_zmod_val] at h1
    rw [h1]
    ring
  have hadd : ∀ x y : ZMod p, φ (x + y) = φ x + φ y := by
    intro x y
    rw [hlin (x + y), hlin x, hlin y, mul_add]
  obtain ⟨v, hv⟩ := φ.surjective 1
  have hmul : φ 1 * v = 1 := by
    have h1 := add_map_eq_mul_one hadd v
    rw [← h1, hv]
  let u : (ZMod p)ˣ := ⟨φ 1, v, hmul, by rw [mul_comm]; exact hmul⟩
  rw [relabelTarget_eq_iff]
  refine ⟨u, fun x => ?_⟩
  simpa [u, φ, Equiv.Perm.mul_apply] using add_map_eq_mul_one hadd x

/-- Two bijections on a finite type that agree off a single point agree everywhere. -/
private theorem eq_of_bijective_eq_off_one {α : Type*} [Fintype α] {f g : α → α}
    (hf : Function.Bijective f) (hg : Function.Bijective g) {b₀ : α}
    (heq : ∀ b, b ≠ b₀ → f b = g b) : ∀ b, f b = g b := by
  intro b
  by_cases hb : b = b₀
  · rw [hb]
    by_contra hne
    obtain ⟨c, hc⟩ := hg.2 (f b₀)
    have hcb : c ≠ b₀ := fun h => hne (h ▸ hc.symm)
    have hfc : f c = f b₀ := (heq c hcb).trans hc
    exact hcb (hf.1 hfc)
  · exact heq b hb

/-- **Punctured generator row identifiability (`p - 1` entries):** knowing `p - 1` entries of
a single generator row `a` (omitting any one entry `b₀`) uniquely determines `relabelTarget π₁`
on all of `ZMod p × ZMod p`. -/
theorem row_punctured_identifies_relabelTarget_of_isUnit {π₁ π₂ : Equiv.Perm (ZMod p)}
    {a b₀ : ZMod p} (hu : IsUnit (π₁.symm a))
    (hrow : ∀ b : ZMod p, b ≠ b₀ → relabelTarget π₁ (a, b) = relabelTarget π₂ (a, b)) :
    relabelTarget π₁ = relabelTarget π₂ := by
  have hfull : ∀ b : ZMod p, relabelTarget π₁ (a, b) = relabelTarget π₂ (a, b) :=
    eq_of_bijective_eq_off_one (relabelTarget_row_bijective π₁ a)
      (relabelTarget_row_bijective π₂ a) hrow
  exact row_identifies_relabelTarget_of_isUnit hu hfull

/-- **Prime row identifiability (`p - 1` non-identity entries):** when `p` is prime, knowing the
`p - 1` non-identity entries of ANY non-identity row `a ≠ π₁ 0` uniquely determines
`relabelTarget π₁` on all of `ZMod p × ZMod p`. -/
theorem row_nonIdentity_identifies_relabelTarget_prime {p : ℕ} [Fact (Nat.Prime p)]
    {π₁ π₂ : Equiv.Perm (ZMod p)} {a : ZMod p} (ha : a ≠ π₁ 0)
    (hrow : ∀ b : ZMod p, b ≠ π₁ 0 → relabelTarget π₁ (a, b) = relabelTarget π₂ (a, b)) :
    relabelTarget π₁ = relabelTarget π₂ := by
  have hne0 : π₁.symm a ≠ 0 := by
    intro h0
    apply ha
    calc a = π₁ (π₁.symm a) := (π₁.apply_symm_apply a).symm
      _ = π₁ 0 := by rw [h0]
  exact row_punctured_identifies_relabelTarget_of_isUnit (IsUnit.mk0 _ hne0) hrow

end Core

end OpenTheory.Assumptions.Instances.RelabelledModularAddition
