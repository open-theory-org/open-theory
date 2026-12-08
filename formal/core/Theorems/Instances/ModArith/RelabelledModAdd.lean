import Objects.Setup
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Instances.ModArith
import Foundations.Probability.Hypergeometric
import Theorems.Generalization.WithoutReplacement
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Relabelled Modular Addition: Orbit–Stabilizer, Identifiability & `Θ(p log p)` Sample Complexity

Grounds the complete algebraic, identifiability, and without-replacement sample-complexity portrait
for relabelled modular addition `relabelTarget π (a, b) = π (π.symm a + π.symm b)` directly onto the
Stage 2/3 spine (`Assumptions.Instances.ModArith`, `Objects.BatchSetup`, `Problems.Identifiable`,
`Problems.TheoremFamily`, `Problems.Dominates`, `Foundations.Probability.Hypergeometric`, and
`Theorems.Generalization.WithoutReplacement`):

1. **Orbit–Stabilizer & Identifiability (`Section 0`):** exact stabilizer isomorphism
   `relabelTargetStabilizer p ≃* (ZMod p)ˣ ≃* Multiplicative (AddAut (ZMod p))`, exact hypothesis
   class cardinality `Nat.card (relabelHypothesisClass p) = p.factorial / Nat.totient p` (and
   `p * (p - 2).factorial` for prime `p`), non-identifiability of `π` for `p ≥ 3`, distributional
   `Problems.Identifiable` on `relabelRegion`, relational identifiability of `π` up to `(ZMod p)ˣ`,
   and punctured generator-row identifiability from `p - 1` entries.
2. **Naive union-bound vacuity (`Section 1`):** any transposition disagrees with standard addition
   on at most `6 * p` pairs (`disagreeFrac ≤ 6 / p`), so the naive uniform union bound stays `≥ 1`
   even at full table size `n = p²` for large `p`.
3. **BLR stability & sharp `Θ(p log p)` distance-stratified upper bound (`Section 2`):** every
   `f ∈ relabelHypothesisClass p` with `disagreeFrac < 1/8` has a coset representative `τ` moving
   `k < p / 4` points with at least `k * (p - 2 * k)` disagreements and at most `p ^ k`
   representatives at distance `k`, yielding exact recovery w.p. `≥ 1 - δ` for
   `n ≥ 8 * p * log (4 * p / δ)`.
4. **Matching `Ω(p log p)` missing-symbol lower bound (`Section 3`):** exact negative correlation
   under without-replacement sampling plus Chebyshev yields ambiguity w.p. `≥ 1 / 2` for `p ≥ 17`
   and `n ≤ (p / 24) * log (p - 1)`.
5. **Spine `TheoremFamily` & kernel-checked `Dominates` (`Section 4`):** packages identifiability,
   stratified recovery, and missing-symbol lower bounds as `Problems.TheoremFamily` records on
   `relabelRegion` / `exactRegion` with kernel-checked `Dominates` edges. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Foundations.Probability.Hypergeometric
open OpenTheory.Theorems.Generalization.WithoutReplacement
open OpenTheory.Problems
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd

/-! ## Section 0: Orbit–Stabilizer, Class Cardinality & Identifiability -/

section OrbitStabilizer

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem relabelTarget_mul (σ π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) :
    relabelTarget (σ * π) x = σ (relabelTarget π (σ.symm x.1, σ.symm x.2)) :=
  rfl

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
    | succ k ih => rw [Nat.cast_succ, hadd, ih, add_mul, one_mul]
  have hx := hnat x.val
  rw [ZMod.natCast_zmod_val] at hx
  rw [hx, mul_comm]

theorem relabelTarget_eq_one_iff (σ : Equiv.Perm (ZMod p)) :
    relabelTarget σ = relabelTarget 1 ↔ ∃ u : (ZMod p)ˣ, σ = unitMulPerm u := by
  rw [relabelTarget_eq_iff σ 1]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, Equiv.ext fun x => ?_⟩
    exact hu x
  · rintro ⟨u, rfl⟩
    exact ⟨u, fun _ => rfl⟩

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
       map_one' := by ext x; simp
       map_mul' := fun u v => by ext x; simp [Equiv.Perm.mul_apply, mul_assoc] } :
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
  left_inv σ := by ext x; rfl
  right_inv φ := by apply Multiplicative.toAdd.injective; ext x; rfl
  map_mul' σ τ := by apply Multiplicative.toAdd.injective; ext x; rfl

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
    exact unitMulPerm_injective (mul_left_cancel h)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨u, hu⟩ := (relabelTarget_eq_iff σ π).mp hσ.2
    refine ⟨u, Finset.mem_univ _, Equiv.ext fun x => ?_⟩
    apply π.symm.injective
    simpa [Equiv.Perm.mul_apply] using (hu x).symm

/-- Exact orbit-stabilizer product identity on `relabelHypothesisClass p`. -/
theorem card_relabelHypothesisClass_mul_totient (p : ℕ) [NeZero p] :
    Fintype.card {f // f ∈ relabelHypothesisClass p} * Nat.totient p = p.factorial := by
  have himg : (Finset.univ.image (relabelTarget (p := p))).card =
      Fintype.card {f // f ∈ relabelHypothesisClass p} := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp [relabelHypothesisClass, Set.mem_range]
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

/-- Exact cardinality of `relabelHypothesisClass p`. -/
theorem fintypeCard_relabelHypothesisClass (p : ℕ) [NeZero p] :
    Fintype.card {f // f ∈ relabelHypothesisClass p} = p.factorial / Nat.totient p := by
  have hpos : 0 < Nat.totient p := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [← card_relabelHypothesisClass_mul_totient p, Nat.mul_div_cancel _ hpos]

/-- `Nat.card` form of `fintypeCard_relabelHypothesisClass`. -/
theorem card_relabelHypothesisClass (p : ℕ) [NeZero p] :
    Nat.card (relabelHypothesisClass p) = p.factorial / Nat.totient p := by
  rw [Nat.card_eq_fintype_card, fintypeCard_relabelHypothesisClass p]

/-- Prime specialization: for prime `p`, `Nat.card (relabelHypothesisClass p) = p * (p - 2)!`. -/
theorem card_relabelHypothesisClass_prime (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Nat.card (relabelHypothesisClass p) = p * (p - 2).factorial := by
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
  rw [card_relabelHypothesisClass p, htot, hfac, Nat.mul_div_cancel _ hpos]

/-- Non-identifiability of the permutation `π` for every `p ≥ 3`. -/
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
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · funext x
    rw [relabelTarget_one]
    simp [relabelTarget, addTarget, add_comm]
  · rw [relabelTask_eq_iff]
    funext x
    rw [relabelTarget_one]
    simp [relabelTarget, addTarget, add_comm]

/-- **Distributional identifiability under `relabelRegion` (`Problems.Identifiable`):**
for `1 ≤ n ≤ p²`, equal dataset laws on `relabelRegion` force equal task kernels. -/
theorem identifiable_relabelTask_region {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    Identifiable (relabelRegion p O Θ U n) (fun s => s.world.task) := by
  rintro s ⟨_, π₁, htask₁, hgw₁⟩ s' ⟨_, π₂, htask₂, hgw₂⟩ hEq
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
    exact Fin.ext (Fin.mk.inj (e'.symm.injective hij))
  have hx0 : x ⟨0, h0lt⟩ = x₀ := by
    dsimp only [x, e']
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right, Equiv.symm_apply_apply]
  let A : Set (Fin n → (ZMod p × ZMod p) × ZMod p) :=
    {d | d ⟨0, h0lt⟩ = (x₀, relabelTarget π₁ x₀)}
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hsamp₁ := hgw₁.withoutReplacement
  have hsamp₂ := hgw₂.withoutReplacement
  have hpos : s.sampling A ≠ 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π₁) hsamp₁,
      Measure.map_apply (measurable_of_countable _) hA]
    rw [Ne, uniformOn_eq_zero_iff (Set.toFinite _)]
    intro hdisj
    have hmem : x ∈ ({y : Fin n → ZMod p × ZMod p | Function.Injective y} ∩
        ((fun y i => (y i, relabelTarget π₁ (y i))) ⁻¹' A)) :=
      ⟨hx_inj, by simp [A, hx0]⟩
    rw [hdisj] at hmem
    exact hmem
  by_contra hne
  have hzero : s'.sampling A = 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π₂) hsamp₂,
      Measure.map_apply (measurable_of_countable _) hA]
    have hempty : (fun y : Fin n → ZMod p × ZMod p => fun i => (y i, relabelTarget π₂ (y i))) ⁻¹'
        A = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, A,
        Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      exact hne (h1 ▸ h2).symm
    rw [hempty, measure_empty]
  rw [hEq] at hpos
  exact hpos hzero

/-- **Relational identifiability of `π` up to `(ZMod p)ˣ` scaling** on `relabelRegion`. -/
theorem identifiableUpTo_perm_relabelRegion {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p)
    {s s' : BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n}
    (hs : s ∈ relabelRegion p O Θ U n) (hs' : s' ∈ relabelRegion p O Θ U n)
    {π₁ π₂ : Equiv.Perm (ZMod p)}
    (ht₁ : s.world.task = relabelTask π₁) (ht₂ : s'.world.task = relabelTask π₂)
    (hEq : s.sampling = s'.sampling) : permEquiv π₁ π₂ := by
  have htask : s.world.task = s'.world.task :=
    identifiable_relabelTask_region hn1 hn2 s hs s' hs' hEq
  rw [ht₁, ht₂, relabelTask_eq_iff, relabelTarget_eq_iff] at htask
  exact htask

/-- Single generator row identifiability: knowing row `a` for a generator (`IsUnit (π₁.symm a)`)
uniquely determines `relabelTarget π₁`. -/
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
    have hga2 : π₂.symm a = φ g.val := by simp [φ, Equiv.Perm.mul_apply, ← hga]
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

/-- Punctured generator row identifiability from `p - 1` entries. -/
theorem row_punctured_identifies_relabelTarget_of_isUnit {π₁ π₂ : Equiv.Perm (ZMod p)}
    {a b₀ : ZMod p} (hu : IsUnit (π₁.symm a))
    (hrow : ∀ b : ZMod p, b ≠ b₀ → relabelTarget π₁ (a, b) = relabelTarget π₂ (a, b)) :
    relabelTarget π₁ = relabelTarget π₂ :=
  row_identifies_relabelTarget_of_isUnit hu
    (eq_of_bijective_eq_off_one (relabelTarget_row_bijective π₁ a)
      (relabelTarget_row_bijective π₂ a) hrow)

/-- For prime `p`, the `p - 1` non-identity entries of any non-identity row identify `relabelTarget π₁`. -/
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

end OrbitStabilizer

/-! ## Section 1: Naive Union-Bound Vacuity Against Transpositions -/

section NaiveVacuity

variable {p : ℕ} [NeZero p]

/-- Any transposition `Equiv.swap a b` disagrees with `relabelTarget 1` on at most `6 * p` pairs. -/
theorem transposition_disagreement_le (a b : ZMod p) :
    disagreeCount (relabelTarget (Equiv.swap a b)) (relabelTarget 1) ≤ 6 * p := by
  let τ : Equiv.Perm (ZMod p) := Equiv.swap a b
  let S1 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun y : ZMod p => (a, y))
  let S2 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun y : ZMod p => (b, y))
  let S3 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, a))
  let S4 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, b))
  let S5 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, a - x))
  let S6 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, b - x))
  have hsub : disagreeSet (relabelTarget τ) (relabelTarget 1) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    intro q hq
    rcases q with ⟨x, y⟩
    have hq' : relabelTarget τ (x, y) ≠ relabelTarget 1 (x, y) := by
      simpa [disagreeSet] using hq
    rw [relabelTarget_one] at hq'
    have hne : τ (τ.symm x + τ.symm y) ≠ x + y := hq'
    by_cases hx1 : x = a
    · subst hx1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ y))))))
    by_cases hx2 : x = b
    · subst hx2
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ y))))))
    by_cases hy1 : y = a
    · subst hy1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))))
    by_cases hy2 : y = b
    · subst hy2
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    by_cases hxy1 : x + y = a
    · have hy : y = a - x := eq_sub_of_add_eq' hxy1
      rw [hy]
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    by_cases hxy2 : x + y = b
    · have hy : y = b - x := eq_sub_of_add_eq' hxy2
      rw [hy]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    exfalso
    have htx : τ.symm x = x := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne hx1 hx2
    have hty : τ.symm y = y := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne hy1 hy2
    have htxy : τ (x + y) = x + y := Equiv.swap_apply_of_ne_of_ne hxy1 hxy2
    rw [htx, hty, htxy] at hne
    exact hne rfl
  have hle : ∀ S : Finset (ZMod p × ZMod p),
      (∃ f : ZMod p → ZMod p × ZMod p, S = Finset.univ.image f) → S.card ≤ p := by
    rintro S ⟨f, rfl⟩
    exact (Finset.card_image_le).trans_eq (by rw [Finset.card_univ, ZMod.card])
  have h1 : S1.card ≤ p := hle S1 ⟨_, rfl⟩
  have h2 : S2.card ≤ p := hle S2 ⟨_, rfl⟩
  have h3 : S3.card ≤ p := hle S3 ⟨_, rfl⟩
  have h4 : S4.card ≤ p := hle S4 ⟨_, rfl⟩
  have h5 : S5.card ≤ p := hle S5 ⟨_, rfl⟩
  have h6 : S6.card ≤ p := hle S6 ⟨_, rfl⟩
  calc disagreeCount (relabelTarget τ) (relabelTarget 1)
      ≤ (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5).card + S6.card := Finset.card_union_le _ _
    _ ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card + S5.card + S6.card := by
        linarith [Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5]
    _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card + S5.card + S6.card := by
        linarith [Finset.card_union_le (S1 ∪ S2 ∪ S3) S4]
    _ ≤ (S1 ∪ S2).card + S3.card + S4.card + S5.card + S6.card := by
        linarith [Finset.card_union_le (S1 ∪ S2) S3]
    _ ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by
        linarith [Finset.card_union_le S1 S2]
    _ ≤ 6 * p := by omega

/-- Any transposition has population disagreement risk at most `6 / p`. -/
theorem transposition_disagreeFrac_le (a b : ZMod p) :
    disagreeFrac (relabelTarget (Equiv.swap a b)) (relabelTarget 1) ≤ 6 / (p : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  unfold disagreeFrac
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hcnt : (disagreeCount (relabelTarget (Equiv.swap a b)) (relabelTarget 1) : ℝ) ≤
      6 * (p : ℝ) := by
    exact_mod_cast transposition_disagreement_le a b
  rw [div_le_div_iff₀ (mul_pos hp hp) hp]
  nlinarith

omit [NeZero p] in
/-- For `p ≥ 2`, `Equiv.swap 0 1` defines a distinct hypothesis from `relabelTarget 1`. -/
theorem swap_zero_one_ne_target_one (hp : 2 ≤ p) :
    relabelTarget (Equiv.swap (0 : ZMod p) 1) ≠ relabelTarget 1 := by
  intro h
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro heq
    have hval := congrArg ZMod.val heq
    have h1 : ((1 : ℕ) : ZMod p).val = 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero] at hval
    simp only [Nat.cast_one] at h1
    omega
  have h1 := congrFun h (1, 1)
  rw [relabelTarget_one] at h1
  simp only [relabelTarget, addTarget, Equiv.symm_swap, Equiv.swap_apply_right,
    add_zero, Equiv.swap_apply_left] at h1
  have h0 : (0 : ZMod p) = 1 :=
    add_left_cancel (a := (1 : ZMod p)) (by simpa [add_zero] using h1)
  exact h01 h0

/-- For `p ≥ 4`, `Equiv.swap 1 2` defines a distinct hypothesis from `relabelTarget 1`. -/
theorem swap_one_two_ne_target_one (hp : 4 ≤ p) :
    relabelTarget (Equiv.swap (1 : ZMod p) 2) ≠ relabelTarget 1 := by
  intro h
  have hval_lt : ∀ k : ℕ, k < p → ((k : ℕ) : ZMod p).val = k := fun k hk => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have hne14 : (1 : ZMod p) ≠ 4 := by
    intro heq
    have hval := congrArg ZMod.val heq
    by_cases hp4 : p = 4
    · subst hp4
      have h1 : ((1 : ZMod 4).val) = 1 := rfl
      have h4 : ((4 : ZMod 4).val) = 0 := rfl
      omega
    · have h1 : (1 : ZMod p).val = 1 := by simpa using hval_lt 1 (by omega)
      have h4 : (4 : ZMod p).val = 4 := by simpa using hval_lt 4 (by omega)
      omega
  have hne24 : (2 : ZMod p) ≠ 4 := by
    intro heq
    have hval := congrArg ZMod.val heq
    by_cases hp4 : p = 4
    · subst hp4
      have h2 : ((2 : ZMod 4).val) = 2 := rfl
      have h4 : ((4 : ZMod 4).val) = 0 := rfl
      omega
    · have h2 : (2 : ZMod p).val = 2 := by simpa using hval_lt 2 (by omega)
      have h4 : (4 : ZMod p).val = 4 := by simpa using hval_lt 4 (by omega)
      omega
  have h1 := congrFun h (1, 1)
  rw [relabelTarget_one] at h1
  simp only [relabelTarget, addTarget, Equiv.symm_swap, Equiv.swap_apply_left] at h1
  have h22 : (2 : ZMod p) + 2 = 4 := by norm_num
  have h11 : (1 : ZMod p) + 1 = 2 := by norm_num
  rw [h22, h11, Equiv.swap_apply_of_ne_of_ne (Ne.symm hne14) (Ne.symm hne24)] at h1
  exact hne24 h1.symm

/-- Whenever `n * (6 / p) ≤ log |H_p|`, the naive uniform union bound is vacuous (`≥ 1`). -/
theorem naive_union_bound_vacuous {n : ℕ}
    (hn : (n : ℝ) * (6 / (p : ℝ)) ≤ Real.log (Nat.card (relabelHypothesisClass p) : ℝ)) :
    1 ≤ (Nat.card (relabelHypothesisClass p) : ℝ) * Real.exp (-(n : ℝ) * (6 / (p : ℝ))) := by
  have hcard_pos : (0 : ℝ) < (Nat.card (relabelHypothesisClass p) : ℝ) := by
    rw [card_relabelHypothesisClass p]
    have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have htot_le : Nat.totient p ≤ p.factorial :=
      (Nat.totient_le p).trans (Nat.self_le_factorial p)
    exact Nat.cast_pos.mpr (Nat.div_pos htot_le htot_pos)
  calc (1 : ℝ)
      = Real.exp (Real.log (Nat.card (relabelHypothesisClass p) : ℝ)) *
          Real.exp (-Real.log (Nat.card (relabelHypothesisClass p) : ℝ)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ = (Nat.card (relabelHypothesisClass p) : ℝ) *
          Real.exp (-Real.log (Nat.card (relabelHypothesisClass p) : ℝ)) := by
        rw [Real.exp_log hcard_pos]
    _ ≤ (Nat.card (relabelHypothesisClass p) : ℝ) * Real.exp (-(n : ℝ) * (6 / (p : ℝ))) := by
        gcongr
        linarith

private theorem pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ (2 * m).factorial := by
  have hprod : ∀ k : ℕ, m ^ k ≤ (m + k).factorial / m.factorial := by
    intro k
    induction k with
    | zero => simp [Nat.div_self (Nat.factorial_pos m)]
    | succ j ih =>
      have hdiv : m.factorial ∣ (m + j).factorial :=
        Nat.factorial_dvd_factorial (Nat.le_add_right m j)
      have hstep : (m + (j + 1)).factorial = (m + j + 1) * (m + j).factorial := by
        rw [← add_assoc, Nat.factorial_succ]
      rw [pow_succ', hstep, Nat.mul_div_assoc _ hdiv]
      exact Nat.mul_le_mul (by omega) ih
  have h2m : m + m = 2 * m := by omega
  have h1 := hprod m
  rw [h2m] at h1
  exact h1.trans (Nat.div_le_self _ _)

/-- Full-table naive vacuity: for `p ≥ 2 * 3^14`, even at `n = p²` the naive uniform union bound
against transposition risk `6 / p` stays `≥ 1`. -/
theorem naive_union_bound_vacuous_full_table (hp : 2 * 3 ^ 14 ≤ p) :
    1 ≤ (Nat.card (relabelHypothesisClass p) : ℝ) *
      Real.exp (-((p * p : ℕ) : ℝ) * (6 / (p : ℝ))) := by
  apply naive_union_bound_vacuous
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlhs : ((p * p : ℕ) : ℝ) * (6 / (p : ℝ)) = 6 * (p : ℝ) := by
    push_cast
    field_simp [hp_pos.ne']
  rw [hlhs]
  let m : ℕ := p / 2
  have hm_ge : 3 ^ 14 ≤ m := by omega
  have h2m_le : 2 * m ≤ p := Nat.mul_div_le p 2
  have hp_le : p ≤ 2 * m + 1 := by omega
  have hcard_ge : m ^ (m - 2) ≤ Nat.card (relabelHypothesisClass p) := by
    rw [card_relabelHypothesisClass p]
    have htot_le : Nat.totient p ≤ m ^ 2 := by
      have h1 : Nat.totient p ≤ p := Nat.totient_le p
      have h2 : p ≤ m * m := by
        calc p ≤ 2 * m + 1 := hp_le
          _ ≤ 3 * m := by omega
          _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
      simpa [sq] using h1.trans h2
    have hfac : m ^ m ≤ p.factorial :=
      (pow_le_factorial_two_mul m).trans (Nat.factorial_le h2m_le)
    have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
    rw [Nat.le_div_iff_mul_le htot_pos]
    calc m ^ (m - 2) * Nat.totient p
        ≤ m ^ (m - 2) * m ^ 2 := Nat.mul_le_mul_left _ htot_le
      _ = m ^ (m - 2 + 2) := (pow_add m (m - 2) 2).symm
      _ = m ^ m := by rw [Nat.sub_add_cancel (by omega)]
      _ ≤ p.factorial := hfac
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp14 : Real.exp 14 < (m : ℝ) := by
    calc Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 14 := pow_lt_pow_left₀ he_lt3 (Real.exp_nonneg 1) (by norm_num)
      _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hlogm : (14 : ℝ) ≤ Real.log (m : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 14) hexp14
    rw [Real.log_exp] at h
    exact h.le
  have hlog_card : ((m - 2 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
      Real.log (Nat.card (relabelHypothesisClass p) : ℝ) := by
    have hm_pow_pos : (0 : ℝ) < ((m ^ (m - 2) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    calc ((m - 2 : ℕ) : ℝ) * Real.log (m : ℝ)
        = Real.log ((m : ℝ) ^ (m - 2)) := (Real.log_pow (m : ℝ) (m - 2)).symm
      _ = Real.log ((m ^ (m - 2) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (Nat.card (relabelHypothesisClass p) : ℝ) :=
          Real.log_le_log hm_pow_pos (Nat.cast_le.mpr hcard_ge)
  have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
  have hm_real : (3 ^ 14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hp_real : (p : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hp_le
  have hstep : 6 * (p : ℝ) ≤ ((m - 2 : ℕ) : ℝ) * 14 := by
    rw [hm_sub]
    nlinarith
  exact hstep.trans ((mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg _)).trans hlog_card)

end NaiveVacuity

/-! ## Section 2: Disagreement Stratification, BLR Stability & `Θ(p log p)` Exact Recovery -/

section StratifiedUpperBound

variable {p : ℕ} [NeZero p]

/-- Relabelling both functions on the left by `π` preserves the disagreement count. -/
theorem disagreeCount_relabel_mul (π σ : Equiv.Perm (ZMod p)) :
    disagreeCount (relabelTarget (π * σ)) (relabelTarget π) =
      disagreeCount (relabelTarget σ) (relabelTarget 1) := by
  unfold disagreeCount
  refine Finset.card_bij (fun q _ => (π.symm q.1, π.symm q.2)) ?_ ?_ ?_
  · intro q hq
    have hq' : relabelTarget (π * σ) q ≠ relabelTarget π q := by simpa [disagreeSet] using hq
    have hmem : relabelTarget σ (π.symm q.1, π.symm q.2) ≠
        relabelTarget 1 (π.symm q.1, π.symm q.2) := by
      intro heq
      apply hq'
      rw [relabelTarget_mul, heq, relabelTarget_one]
      rfl
    simpa [disagreeSet] using hmem
  · intro q₁ _ q₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (π.symm.injective h1) (π.symm.injective h2)
  · intro q hq
    have hq' : relabelTarget σ q ≠ relabelTarget 1 q := by simpa [disagreeSet] using hq
    refine ⟨(π q.1, π q.2), ?_, by simp⟩
    have hmem : relabelTarget (π * σ) (π q.1, π q.2) ≠ relabelTarget π (π q.1, π q.2) := by
      intro heq
      apply hq'
      rw [relabelTarget_mul] at heq
      have h1 := π.injective heq
      rw [relabelTarget_one]
      simpa [relabelTarget, addTarget] using h1
    simpa [disagreeSet] using hmem

omit [NeZero p] in
/-- Agreement of `relabelTarget σ` with standard addition is equivalent to additivity of `σ.symm`. -/
theorem relabelTarget_eq_add_iff (σ : Equiv.Perm (ZMod p)) (x y : ZMod p) :
    relabelTarget σ (x, y) = relabelTarget 1 (x, y) ↔
      σ.symm (x + y) = σ.symm x + σ.symm y := by
  rw [relabelTarget_one]
  simp only [relabelTarget, addTarget]
  constructor
  · intro h
    have h1 := congrArg σ.symm h
    simpa using h1.symm
  · intro h
    have h1 := congrArg σ h
    simpa using h1.symm

/-- The finite set of points moved by a permutation `τ : Equiv.Perm (ZMod p)`. -/
def movedPoints (τ : Equiv.Perm (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter (fun x => τ x ≠ x)

/-- Structural disagreement lower bound: a permutation moving `k` points disagrees on at least
`k * (p - 2 * k)` pairs. -/
theorem disagreement_count_ge_of_movedPoints (τ : Equiv.Perm (ZMod p)) :
    (movedPoints τ).card * (p - 2 * (movedPoints τ).card) ≤
      disagreeCount (relabelTarget τ.symm) (relabelTarget 1) := by
  let M : Finset (ZMod p) := movedPoints τ
  let k : ℕ := M.card
  let goodY : ZMod p → Finset (ZMod p) := fun x =>
    Finset.univ.filter (fun y : ZMod p => y ∉ M ∧ x + y ∉ M)
  let badPairs : Finset (ZMod p × ZMod p) := (M.sigma goodY).image (fun q => (q.1, q.2))
  have hsub : badPairs ⊆ disagreeSet (relabelTarget τ.symm) (relabelTarget 1) := by
    intro q hq
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_sigma] at hxy
    rcases hxy with ⟨hxM, hy⟩
    rw [Finset.mem_filter] at hy
    rcases hy with ⟨_, hyM, hxyM⟩
    have hne_pair : relabelTarget τ.symm (x, y) ≠ relabelTarget 1 (x, y) := by
      rw [ne_eq, relabelTarget_eq_add_iff]
      simp only [Equiv.symm_symm]
      have hxne : τ x ≠ x := (Finset.mem_filter.mp hxM).2
      have hyeq : τ y = y := by
        by_contra h
        exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      have hxyeq : τ (x + y) = x + y := by
        by_contra h
        exact hxyM (Finset.mem_filter.mpr ⟨Finset.mem_univ (x + y), h⟩)
      rw [hyeq, hxyeq]
      intro heq
      exact hxne (add_right_cancel heq.symm)
    simpa [disagreeSet] using hne_pair
  have hcard_goodY : ∀ x : ZMod p, p - 2 * k ≤ (goodY x).card := by
    intro x
    let excl : Finset (ZMod p) := M ∪ M.image (fun z => z - x)
    have hexcl_card : excl.card ≤ 2 * k := by
      calc excl.card ≤ M.card + (M.image (fun z => z - x)).card := Finset.card_union_le _ _
        _ ≤ M.card + M.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * k := by omega
    have hsub_compl : Finset.univ \ excl ⊆ goodY x := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ y, ?_, ?_⟩
      · intro hyM
        exact hy.2 (Finset.mem_union_left _ hyM)
      · intro hxyM
        refine hy.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + y, hxyM, ?_⟩))
        ring
    calc p - 2 * k
        ≤ Finset.univ.card - excl.card := by
          rw [Finset.card_univ, ZMod.card]
          exact Nat.sub_le_sub_left hexcl_card p
      _ ≤ (Finset.univ \ excl).card := Finset.le_card_sdiff excl Finset.univ
      _ ≤ (goodY x).card := Finset.card_le_card hsub_compl
  have hcard_bad : badPairs.card = ∑ x ∈ M, (goodY x).card := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Sigma.ext h1 (heq_of_eq h2)), Finset.card_sigma]
  calc k * (p - 2 * k)
      = ∑ _x ∈ M, (p - 2 * k) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ M, (goodY x).card := Finset.sum_le_sum fun x _ => hcard_goodY x
    _ = badPairs.card := hcard_bad.symm
    _ ≤ disagreeCount (relabelTarget τ.symm) (relabelTarget 1) := Finset.card_le_card hsub

/-- The number of permutations of `ZMod p` moving exactly `k` points is at most `p ^ k`. -/
theorem card_perm_movedPoints_eq_le (k : ℕ) :
    (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => (movedPoints τ).card = k)).card ≤
      p ^ k := by
  let S_k : Finset (Finset (ZMod p)) := Finset.powersetCard k (Finset.univ : Finset (ZMod p))
  have hdecomp :
      (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => (movedPoints τ).card = k)).card =
        ∑ S ∈ S_k, (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => movedPoints τ = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        S_k, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨movedPoints τ, h, rfl⟩, fun ⟨S, hS, heq⟩ => heq ▸ hS⟩
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro τ _ h1 h2
      exact hne (h1.symm.trans h2)
  have hfiber : ∀ S ∈ S_k,
      (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => movedPoints τ = S)).card ≤
        k.factorial := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let restrict :
        {τ : Equiv.Perm (ZMod p) // movedPoints τ = S} → Equiv.Perm {x : ZMod p // x ∈ S} :=
      fun ⟨τ, hτ⟩ =>
        { toFun := fun x => ⟨τ x.1, by
            suffices τ x.1 ∈ movedPoints τ by rwa [hτ] at this
            rw [movedPoints, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            intro hfix
            have hxM : x.1 ∈ movedPoints τ := hτ.symm ▸ x.2
            exact (Finset.mem_filter.mp hxM).2 (τ.injective hfix)⟩
          invFun := fun x => ⟨τ.symm x.1, by
            suffices τ.symm x.1 ∈ movedPoints τ by rwa [hτ] at this
            rw [movedPoints, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            intro hfix
            have hxM : x.1 ∈ movedPoints τ := hτ.symm ▸ x.2
            have h1 : τ x.1 = x.1 := by
              have := congrArg τ hfix
              simpa using this
            exact (Finset.mem_filter.mp hxM).2 h1⟩
          left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (τ.apply_symm_apply x.1) }
    have hinj : Function.Injective restrict := by
      intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ h
      refine Subtype.ext (Equiv.ext fun x => ?_)
      by_cases hx : x ∈ S
      · exact congrArg (fun σ : Equiv.Perm {y : ZMod p // y ∈ S} => (σ ⟨x, hx⟩).1) h
      · have h1 : τ₁ x = x := by
          by_contra hne
          exact hx (hτ₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
        have h2 : τ₂ x = x := by
          by_contra hne
          exact hx (hτ₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
        exact h1.trans h2.symm
    have hle := Fintype.card_le_of_injective restrict hinj
    rw [Fintype.card_subtype, Fintype.card_perm, Fintype.card_coe, hScard] at hle
    exact hle
  calc (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => (movedPoints τ).card = k)).card
      = ∑ S ∈ S_k,
          (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => movedPoints τ = S)).card := hdecomp
    _ ≤ ∑ _S ∈ S_k, k.factorial := Finset.sum_le_sum hfiber
    _ = S_k.card * k.factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ = p.choose k * k.factorial := by
        rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
    _ = p.descFactorial k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ p ^ k := Nat.descFactorial_le_pow p k

/-- Self-contained BLR stability for permutations: small disagreement (`< 1/8`) implies a unit-scaled
coset representative moves strictly fewer than `p / 4` points. -/
theorem perm_near_unitMul_of_small_disagree (φ : Equiv.Perm (ZMod p))
    (hsmall : 8 * disagreeCount (relabelTarget φ.symm) (relabelTarget 1) < p * p) :
    ∃ u : (ZMod p)ˣ,
      4 * (movedPoints ((unitMulPerm u)⁻¹ * φ)).card < p ∧
      relabelTarget ((unitMulPerm u)⁻¹ * φ).symm = relabelTarget φ.symm := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let badAdd : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun q : ZMod p × ZMod p => φ (q.1 + q.2) ≠ φ q.1 + φ q.2)
  have hD_eq : badAdd.card = disagreeCount (relabelTarget φ.symm) (relabelTarget 1) := by
    unfold disagreeCount
    congr 1
    ext ⟨x, y⟩
    simp only [badAdd, disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [relabelTarget_eq_add_iff]
    simp
  let D : ℕ := badAdd.card
  have h8D : 8 * D < p * p := by simpa [D, hD_eq] using hsmall
  let votes : ZMod p → ZMod p → ℕ := fun x v =>
    (Finset.univ.filter (fun y : ZMod p => φ (x + y) - φ y = v)).card
  have hmax : ∀ x : ZMod p, ∃ v : ZMod p, ∀ w : ZMod p, votes x w ≤ votes x v := fun x => by
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) (votes x)
      Finset.univ_nonempty
    exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩
  let g : ZMod p → ZMod p := fun x => (hmax x).choose
  have hg_max : ∀ x w : ZMod p, votes x w ≤ votes x (g x) := fun x => (hmax x).choose_spec
  have hvotes_sum : ∀ x : ZMod p, ∑ v : ZMod p, votes x v = p := by
    intro x
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun y : ZMod p => φ (x + y) - φ y) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [votes, Finset.card_univ, ZMod.card] using h1.symm
  have hvote_lb : ∀ x : ZMod p, (p - votes x (g x)) * p ≤ 2 * D := by
    intro x
    let coll : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter (fun q : ZMod p × ZMod p => φ (x + q.1) - φ q.1 = φ (x + q.2) - φ q.2)
    let nonColl : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter (fun q : ZMod p × ZMod p => φ (x + q.1) - φ q.1 ≠ φ (x + q.2) - φ q.2)
    have hpart : coll.card + nonColl.card = p * p := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod, ZMod.card]
    have hcoll_le : coll.card ≤ votes x (g x) * p := by
      have hcoll_eq : coll.card = ∑ v : ZMod p, votes x v * votes x v := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := fun q : ZMod p × ZMod p => φ (x + q.1) - φ q.1) (s := coll)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have heq : (coll.filter (fun q => φ (x + q.1) - φ q.1 = v)) =
            (Finset.univ.filter (fun y => φ (x + y) - φ y = v)) ×ˢ
              (Finset.univ.filter (fun z => φ (x + z) - φ z = v)) := by
          ext ⟨y, z⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, coll]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
        rw [heq, Finset.card_product]
      rw [hcoll_eq]
      calc ∑ v : ZMod p, votes x v * votes x v
          ≤ ∑ v : ZMod p, votes x (g x) * votes x v :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hg_max x v)
        _ = votes x (g x) * ∑ v : ZMod p, votes x v := (Finset.mul_sum _ _ _).symm
        _ = votes x (g x) * p := by rw [hvotes_sum x]
    have hnonColl_le : nonColl.card ≤ 2 * D := by
      let B1 : Finset (ZMod p × ZMod p) :=
        Finset.univ.filter (fun q : ZMod p × ZMod p => φ (x + q.1 + q.2) ≠ φ (x + q.1) + φ q.2)
      let B2 : Finset (ZMod p × ZMod p) :=
        Finset.univ.filter (fun q : ZMod p × ZMod p => φ (x + q.2 + q.1) ≠ φ (x + q.2) + φ q.1)
      have hsub : nonColl ⊆ B1 ∪ B2 := by
        intro q hq
        rw [Finset.mem_filter] at hq
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have h1 : φ (x + q.1 + q.2) = φ (x + q.1) + φ q.2 := by
          by_contra hne
          exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
        have h2 : φ (x + q.2 + q.1) = φ (x + q.2) + φ q.1 := by
          by_contra hne
          exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
        have heq_arg : x + q.1 + q.2 = x + q.2 + q.1 := by ring
        rw [heq_arg] at h1
        have h3 : φ (x + q.1) + φ q.2 = φ (x + q.2) + φ q.1 := h1.symm.trans h2
        apply hq.2
        exact sub_eq_sub_iff_add_eq_add.mpr h3
      have hB1 : B1.card = D := by
        refine Finset.card_bij (fun q _ => (x + q.1, q.2)) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2⟩
        · intro q₁ _ q₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (add_left_cancel h1) h2
        · intro r hr
          rw [Finset.mem_filter] at hr
          refine ⟨(r.1 - x, r.2), ?_, by simp⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hr.2⟩
      have hB2 : B2.card = D := by
        refine Finset.card_bij (fun q _ => (x + q.2, q.1)) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2⟩
        · intro q₁ _ q₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 (add_left_cancel h1)
        · intro r hr
          rw [Finset.mem_filter] at hr
          refine ⟨(r.2, r.1 - x), ?_, by simp⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa using hr.2⟩
      calc nonColl.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
        _ ≤ B1.card + B2.card := Finset.card_union_le _ _
        _ = 2 * D := by omega
    have hvle : votes x (g x) ≤ p := by
      calc votes x (g x) ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_filter_le _ _
        _ = p := by rw [Finset.card_univ, ZMod.card]
    have hmul_sub : (p - votes x (g x)) * p = p * p - votes x (g x) * p :=
      Nat.sub_mul p (votes x (g x)) p
    rw [hmul_sub]
    omega
  have hg_add : ∀ a b : ZMod p, g (a + b) = g a + g b := by
    intro a b
    let E1 : Finset (ZMod p) := Finset.univ.filter (fun y => φ (a + y) - φ y ≠ g a)
    let E2 : Finset (ZMod p) := Finset.univ.filter (fun y => φ (b + (a + y)) - φ (a + y) ≠ g b)
    let E3 : Finset (ZMod p) := Finset.univ.filter (fun y => φ ((a + b) + y) - φ y ≠ g (a + b))
    have hE1 : E1.card = p - votes a (g a) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun y => φ (a + y) - φ y = g a)
      rw [Finset.card_univ, ZMod.card] at h
      change votes a (g a) + E1.card = p at h
      omega
    have hE2 : E2.card = p - votes b (g b) := by
      have hbij : E2.card =
          (Finset.univ.filter (fun z : ZMod p => φ (b + z) - φ z ≠ g b)).card := by
        refine Finset.card_bij (fun y _ => a + y) ?_ ?_ ?_
        · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_univ _, hy.2⟩
        · intro y₁ _ y₂ _ h; exact add_left_cancel h
        · intro z hz
          rw [Finset.mem_filter] at hz
          refine ⟨z - a, ?_, by ring⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simpa [add_sub_cancel] using hz.2⟩
      rw [hbij]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun z => φ (b + z) - φ z = g b)
      rw [Finset.card_univ, ZMod.card] at h
      change votes b (g b) + _ = p at h
      rw [← hbij] at h
      omega
    have hE3 : E3.card = p - votes (a + b) (g (a + b)) := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun y => φ ((a + b) + y) - φ y = g (a + b))
      rw [Finset.card_univ, ZMod.card] at h
      change votes (a + b) (g (a + b)) + E3.card = p at h
      omega
    have hunion_mul : (E1 ∪ E2 ∪ E3).card * p < p * p := by
      calc (E1 ∪ E2 ∪ E3).card * p
          ≤ (E1.card + E2.card + E3.card) * p := by
            refine Nat.mul_le_mul_right p ?_
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ = E1.card * p + E2.card * p + E3.card * p := by ring
        _ ≤ 2 * D + 2 * D + 2 * D := by
            rw [hE1, hE2, hE3]
            exact Nat.add_le_add (Nat.add_le_add (hvote_lb a) (hvote_lb b)) (hvote_lb (a + b))
        _ < p * p := by omega
    have hunion_lt : (E1 ∪ E2 ∪ E3).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      exact Nat.lt_of_mul_lt_mul_right hunion_mul
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
    have h1 : φ (a + y) - φ y = g a := by
      by_contra hne
      exact hy (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)))
    have h2 : φ (b + (a + y)) - φ (a + y) = g b := by
      by_contra hne
      exact hy (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)))
    have h3 : φ ((a + b) + y) - φ y = g (a + b) := by
      by_contra hne
      exact hy (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩))
    have harg : b + (a + y) = (a + b) + y := by ring
    rw [← h3, ← h1, ← h2, harg]
    ring
  let diffSet : Finset (ZMod p) := Finset.univ.filter (fun x => φ x ≠ g x)
  let k : ℕ := diffSet.card
  have h4k : 4 * k < p := by
    have hbad_ge : ∑ x ∈ diffSet, votes x (g x) ≤ D := by
      let S : Finset (ZMod p × ZMod p) :=
        (diffSet.sigma fun x => Finset.univ.filter (fun y => φ (x + y) - φ y = g x)).image
          (fun q => (q.1, q.2))
      have hSsub : S ⊆ badAdd := by
        intro q hq
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_sigma] at hxy
        have hne : φ x ≠ g x := (Finset.mem_filter.mp hxy.1).2
        have hv : φ (x + y) - φ y = g x := (Finset.mem_filter.mp hxy.2).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro heq
        apply hne
        rw [← hv, heq]
        ring
      have hScard : S.card = ∑ x ∈ diffSet, votes x (g x) := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Sigma.ext h1 (heq_of_eq h2)), Finset.card_sigma]
      exact hScard ▸ Finset.card_le_card hSsub
    have hmul : k * (p * p - 2 * D) ≤ D * p := by
      calc k * (p * p - 2 * D)
          = ∑ _x ∈ diffSet, (p * p - 2 * D) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ diffSet, votes x (g x) * p := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hv := hvote_lb x
            have hvle : votes x (g x) ≤ p := by
              calc votes x (g x) ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_filter_le _ _
                _ = p := by rw [Finset.card_univ, ZMod.card]
            have hsub : (p - votes x (g x)) * p = p * p - votes x (g x) * p :=
              Nat.sub_mul p (votes x (g x)) p
            rw [hsub] at hv
            omega
        _ = (∑ x ∈ diffSet, votes x (g x)) * p := (Finset.sum_mul _ _ _).symm
        _ ≤ D * p := Nat.mul_le_mul_right p hbad_ge
    have hlt_mul : (4 * k) * (p * p - 2 * D) < p * (p * p - 2 * D) := by
      calc (4 * k) * (p * p - 2 * D)
          = 4 * (k * (p * p - 2 * D)) := by ring
        _ ≤ 4 * (D * p) := Nat.mul_le_mul_left 4 hmul
        _ = p * (4 * D) := by ring
        _ < p * (p * p - 2 * D) := Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hg_inj : Function.Injective g := by
    by_contra hnotinj
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨x₁, x₂, hgx, hne⟩ := hnotinj
    let z : ZMod p := x₁ - x₂
    have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
    have hgz : g z = 0 := by
      have h1 : g z + g x₂ = g x₁ := by rw [← hg_add, sub_add_cancel]
      rw [hgx] at h1
      exact add_right_cancel (h1.trans (zero_add (g x₂)).symm)
    have hfib2 : ∀ w ∈ Finset.univ.image g,
        2 ≤ (Finset.univ.filter (fun x : ZMod p => g x = w)).card := by
      intro w hw
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
      have hmem1 : x ∈ Finset.univ.filter (fun y => g y = g x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      have hmem2 : x + z ∈ Finset.univ.filter (fun y => g y = g x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg_add, hgz, add_zero]⟩
      have hne_xz : x ≠ x + z :=
        fun h => hz_ne (add_left_cancel (h.symm.trans (add_zero x).symm))
      have hpair : ({x, x + z} : Finset (ZMod p)) ⊆ Finset.univ.filter (fun y => g y = g x) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      calc 2 = ({x, x + z} : Finset (ZMod p)).card := (Finset.card_pair hne_xz).symm
        _ ≤ (Finset.univ.filter (fun y => g y = g x)).card := Finset.card_le_card hpair
    have himg2 : 2 * (Finset.univ.image g).card ≤ p := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := g)
        (s := (Finset.univ : Finset (ZMod p))) (t := Finset.univ.image g)
        (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))
      rw [Finset.card_univ, ZMod.card] at hpart
      calc 2 * (Finset.univ.image g).card
          = ∑ _w ∈ Finset.univ.image g, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ Finset.univ.image g, (Finset.univ.filter (fun x => g x = w)).card :=
            Finset.sum_le_sum hfib2
        _ = p := hpart.symm
    have hdiff_ge : p - (Finset.univ.image g).card ≤ k := by
      let miss : Finset (ZMod p) := Finset.univ \ Finset.univ.image g
      have hmiss_card : miss.card = p - (Finset.univ.image g).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
      rw [← hmiss_card]
      have hsub : miss.image φ.symm ⊆ diffSet := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_sdiff] at hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro heq
        rw [φ.apply_symm_apply] at heq
        exact hw.2 (heq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
      calc miss.card = (miss.image φ.symm).card :=
            (Finset.card_image_of_injective _ φ.symm.injective).symm
        _ ≤ k := Finset.card_le_card hsub
    omega
  have hg_lin : ∀ x : ZMod p, g x = g 1 * x := add_map_eq_mul_one hg_add
  have hg_surj : Function.Surjective g := (Finite.injective_iff_surjective).mp hg_inj
  obtain ⟨v, hv⟩ := hg_surj 1
  have hmul1 : g 1 * v = 1 := by rw [← hg_lin v, hv]
  let u : (ZMod p)ˣ := ⟨g 1, v, hmul1, by rw [mul_comm]; exact hmul1⟩
  refine ⟨u, ?_, ?_⟩
  · have hmoved : movedPoints ((unitMulPerm u)⁻¹ * φ) = diffSet := by
      ext x
      dsimp only [diffSet]
      rw [movedPoints, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ne_eq, Equiv.Perm.mul_apply]
      constructor
      · intro hne heq
        apply hne
        change (unitMulPerm u).symm (φ x) = x
        rw [heq, hg_lin x]
        show u.inv * (u.val * x) = x
        rw [← mul_assoc, u.inv_val, one_mul]
      · intro hne heq
        apply hne
        change (unitMulPerm u).symm (φ x) = x at heq
        have h1 := congrArg (unitMulPerm u) heq
        rw [(unitMulPerm u).apply_symm_apply] at h1
        exact h1.trans (hg_lin x).symm
    rw [hmoved]
    exact h4k
  · rw [relabelTarget_eq_iff]
    refine ⟨u, fun x => ?_⟩
    have hinv : ((unitMulPerm u)⁻¹ * φ).symm = φ.symm * unitMulPerm u := by ext y; rfl
    rw [Equiv.symm_symm, hinv, Equiv.Perm.mul_apply, φ.apply_symm_apply]
    rfl

private theorem geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, r ^ k ≤ 2 * r := by
  have haux : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 m, r ^ k) + 2 * r ^ (m + 1) ≤ 2 * r := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : j + 1 ∉ Finset.Icc 1 j := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpow : 2 * r ^ (j + 2) ≤ r ^ (j + 1) := by
        rw [pow_succ]
        have hrp : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 _
        nlinarith
      linarith
  have hnn : 0 ≤ 2 * r ^ (M + 1) := by positivity
  linarith [haux M]

private theorem factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  have haux : ∀ k : ℕ, k ≤ m → k.factorial ≤ m ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  exact haux m le_rfl

/-- **Sharp `Θ(p log p)` distance-stratified exact recovery upper bound:** under
`Sampling.WithoutReplacement (relabelTask π) S` (`p ≥ 2`, `n ≤ p²`), whenever
`n ≥ 8 * p * log (4 * p / δ)` (`0 < δ ≤ 1`), the probability that any incorrect hypothesis in
`relabelHypothesisClass p` achieves zero empirical error is at most `δ`. -/
theorem distance_stratified_recovery_bound (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ} (hn : n ≤ p * p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    (hS : Sampling.WithoutReplacement (relabelTask π) S)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by
    rw [hXcard]; exact Nat.mul_pos (by omega) (by omega)
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  have hmemH : ∀ f, f ∈ H ↔ f ∈ relabelHypothesisClass p := by
    intro f; simp [H, relabelHypothesisClass, Set.mem_range]
  have hevent_eq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} =
        {d | ∃ f ∈ H, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
    ext d; simp only [Set.mem_ofPred_eq, hmemH]
  rw [hevent_eq]
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) := H.filter (fun f => f ≠ relabelTarget π)
  let Hfar : Finset (ZMod p × ZMod p → ZMod p) :=
    Hwrong.filter (fun f => p * p ≤ 8 * disagreeCount f (relabelTarget π))
  let Hclose : Finset (ZMod p × ZMod p → ZMod p) :=
    Hwrong.filter (fun f => 8 * disagreeCount f (relabelTarget π) < p * p)
  have hsplit_sum :
      ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) =
        (∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) +
          (∑ f ∈ Hclose,
            ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) := by
    have hdisj : Disjoint Hfar Hclose := by
      rw [Finset.disjoint_filter]; intro f _ h1 h2; omega
    have hunion : Hfar ∪ Hclose = Hwrong := by
      ext f
      simp only [Finset.mem_union, Hfar, Hclose, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hf
        by_cases h : p * p ≤ 8 * disagreeCount f (relabelTarget π)
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr ⟨hf, Nat.lt_of_not_ge h⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hmain_le :
      S {d | ∃ f ∈ H, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) := by
    calc S {d | ∃ f ∈ H, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
        ≤ ∑ f ∈ Hwrong,
            ENNReal.ofReal
              (((Fintype.card (ZMod p × ZMod p) - disagreeCount f (relabelTarget π)).descFactorial n : ℝ) /
                ((Fintype.card (ZMod p × ZMod p)).descFactorial n : ℝ)) := by
          convert withoutReplacement_stratified_union_bound hnX (relabelTask_deterministic π) hS H
      _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) := by
          refine Finset.sum_le_sum fun f _ => ?_
          exact ENNReal.ofReal_le_ofReal
            (descFactorial_div_le_exp hXpos (disagreeCount_le_card f (relabelTarget π)) hnX)
  have hfar_bound :
      ∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) ≤
        ENNReal.ofReal (δ / 2) := by
    have hHfar_card : Hfar.card ≤ p ^ p := by
      calc Hfar.card ≤ Hwrong.card := Finset.card_filter_le _ _
        _ ≤ H.card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Equiv.Perm (ZMod p))).card := Finset.card_image_le
        _ = p.factorial := by rw [Finset.card_univ, Fintype.card_perm, ZMod.card]
        _ ≤ p ^ p := factorial_le_pow_self p
    have hterm : ∀ f ∈ Hfar,
        ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) := by
      intro f hf
      have h8 : p * p ≤ 8 * disagreeCount f (relabelTarget π) := (Finset.mem_filter.mp hf).2
      have hfrac : (1 : ℝ) / 8 ≤ disagreeFrac f (relabelTarget π) := by
        unfold disagreeFrac
        rw [hXcard, Nat.cast_mul, div_le_div_iff₀ (by norm_num) (mul_pos hp_pos hp_pos)]
        have h8R : (p : ℝ) * (p : ℝ) ≤ 8 * (disagreeCount f (relabelTarget π) : ℝ) := by
          exact_mod_cast h8
        linarith
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hexp_le : (p : ℝ) ^ p * Real.exp (-(n : ℝ) / 8) ≤ δ / 2 := by
      have hlog_ge : (p : ℝ) * Real.log (p : ℝ) + Real.log (2 / δ) ≤ (n : ℝ) / 8 := by
        have h2d : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
        have hlog2d_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h2d
        have hlog_4p : Real.log (p : ℝ) + Real.log (2 / δ) ≤ Real.log (4 * (p : ℝ) / δ) := by
          rw [← Real.log_mul hp_pos.ne' (div_pos (by norm_num) hδ0).ne']
          refine Real.log_le_log (mul_pos hp_pos (div_pos (by norm_num) hδ0)) ?_
          rw [mul_div_assoc', div_le_div_iff₀ hδ0 hδ0]
          nlinarith
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
        have h1 : (p : ℝ) * Real.log (p : ℝ) + Real.log (2 / δ) ≤
            (p : ℝ) * (Real.log (p : ℝ) + Real.log (2 / δ)) := by nlinarith
        have h2 : (p : ℝ) * (Real.log (p : ℝ) + Real.log (2 / δ)) ≤
            (p : ℝ) * Real.log (4 * (p : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left hlog_4p hp_pos.le
        linarith
      have hpow_eq : (p : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log (p : ℝ)) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hp_pos p)]
      rw [hpow_eq, ← Real.exp_add]
      calc Real.exp ((p : ℝ) * Real.log (p : ℝ) + -(n : ℝ) / 8)
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
        _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
        _ = δ / 2 := by field_simp [hδ0.ne']
    calc ∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))
        ≤ ∑ _f ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) := Finset.sum_le_sum hterm
      _ = (Hfar.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p ^ p : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHfar_card) zero_le
      _ = ENNReal.ofReal ((p : ℝ) ^ p * Real.exp (-(n : ℝ) / 8)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hp_pos.le p), ← ENNReal.ofReal_natCast, Nat.cast_pow]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hexp_le
  have hclose_bound :
      ∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) ≤
        ENNReal.ofReal (δ / 2) := by
    let stratum : ℕ → Finset (ZMod p × ZMod p → ZMod p) := fun k =>
      (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => (movedPoints τ).card = k)).image
        (fun τ => relabelTarget (π * τ.symm))
    have hcover : Hclose ⊆ (Finset.Icc 1 (p / 4)).biUnion stratum := by
      intro f hf
      have hfwrong : f ∈ Hwrong := (Finset.mem_filter.mp hf).1
      have hsmall : 8 * disagreeCount f (relabelTarget π) < p * p := (Finset.mem_filter.mp hf).2
      have hfH : f ∈ H := (Finset.mem_filter.mp hfwrong).1
      have hfne : f ≠ relabelTarget π := (Finset.mem_filter.mp hfwrong).2
      obtain ⟨π', -, rfl⟩ := Finset.mem_image.mp hfH
      let σ : Equiv.Perm (ZMod p) := π.symm * π'
      have hpi' : π * σ = π' := by ext x; simp [σ, Equiv.Perm.mul_apply]
      have hdis : disagreeCount (relabelTarget π') (relabelTarget π) =
          disagreeCount (relabelTarget σ) (relabelTarget 1) := by
        rw [← hpi', disagreeCount_relabel_mul]
      rw [hdis] at hsmall
      have hsmall' : 8 * disagreeCount (relabelTarget (σ.symm).symm) (relabelTarget 1) < p * p := by
        simpa using hsmall
      obtain ⟨u, h4k, htarget⟩ := perm_near_unitMul_of_small_disagree σ.symm hsmall'
      let τ : Equiv.Perm (ZMod p) := (unitMulPerm u)⁻¹ * σ.symm
      have htarget' : relabelTarget (π * τ.symm) = relabelTarget π' := by
        rw [← hpi']
        funext x
        rw [relabelTarget_mul, relabelTarget_mul]
        have h1 : relabelTarget τ.symm = relabelTarget σ := by simpa [τ] using htarget
        rw [h1]
      have hk_pos : 1 ≤ (movedPoints τ).card := by
        by_contra h0
        have hcard0 : (movedPoints τ).card = 0 := by omega
        have htau1 : τ = 1 := by
          ext x
          by_contra hne
          have hmem : x ∈ movedPoints τ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
          have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        apply hfne
        have hpi1 : π * (1 : Equiv.Perm (ZMod p)).symm = π := by ext x; rfl
        rw [← htarget', htau1, hpi1]
      have h4k' : 4 * (movedPoints τ).card < p := h4k
      have hk_le : (movedPoints τ).card ≤ p / 4 := by omega
      refine Finset.mem_biUnion.mpr ⟨(movedPoints τ).card, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, rfl⟩, htarget'⟩
    let r : ℝ := (p : ℝ) * Real.exp (-(n : ℝ) / (2 * (p : ℝ)))
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ δ / 4 := by
      have h4p : 1 ≤ 4 * (p : ℝ) / δ := (one_le_div hδ0).mpr (by
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith)
      have hlog_nn : 0 ≤ Real.log (4 * (p : ℝ) / δ) := Real.log_nonneg h4p
      have h2n : 2 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ) := by linarith
      have hexp_arg : Real.log (p : ℝ) - (n : ℝ) / (2 * (p : ℝ)) ≤ Real.log (δ / 4) := by
        have hdiv : Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ) / (2 * (p : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hlog_sub : Real.log (p : ℝ) - Real.log (4 * (p : ℝ) / δ) = Real.log (δ / 4) := by
          rw [← Real.log_div hp_pos.ne' (div_pos (by positivity) hδ0).ne']
          congr 1
          field_simp [hp_pos.ne', hδ0.ne']
        linarith
      calc r = Real.exp (Real.log (p : ℝ)) * Real.exp (-(n : ℝ) / (2 * (p : ℝ))) := by
            rw [Real.exp_log hp_pos]
        _ = Real.exp (Real.log (p : ℝ) - (n : ℝ) / (2 * (p : ℝ))) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (Real.log (δ / 4)) := Real.exp_le_exp.mpr hexp_arg
        _ = δ / 4 := Real.exp_log (by positivity)
    have hr_half : r ≤ 1 / 2 := by linarith
    have hstratum_le : ∀ k ∈ Finset.Icc 1 (p / 4),
        ∑ f ∈ stratum k, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) ≤
          ENNReal.ofReal (r ^ k) := by
      intro k hk
      have hk_le : k ≤ p / 4 := (Finset.mem_Icc.mp hk).2
      have hterm : ∀ f ∈ stratum k,
          ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) ≤
            ENNReal.ofReal (Real.exp (-(n : ℝ) / (2 * (p : ℝ))) ^ k) := by
        intro f hf
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hf
        have hτk : (movedPoints τ).card = k := (Finset.mem_filter.mp hτ).2
        have hdis_ge : k * (p - 2 * k) ≤
            disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) := by
          rw [disagreeCount_relabel_mul, ← hτk]
          exact disagreement_count_ge_of_movedPoints τ
        have hfrac_ge : (k : ℝ) / (2 * (p : ℝ)) ≤
            disagreeFrac (relabelTarget (π * τ.symm)) (relabelTarget π) := by
          unfold disagreeFrac
          rw [hXcard, Nat.cast_mul, div_le_div_iff₀ (by positivity) (mul_pos hp_pos hp_pos)]
          have hp2k : (p : ℝ) ≤ 2 * ((p - 2 * k : ℕ) : ℝ) := by
            have hnat : p ≤ 2 * (p - 2 * k) := by omega
            exact_mod_cast hnat
          have hdisR : (k : ℝ) * ((p - 2 * k : ℕ) : ℝ) ≤
              (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) := by
            exact_mod_cast hdis_ge
          calc (k : ℝ) * ((p : ℝ) * (p : ℝ))
              = (p : ℝ) * ((k : ℝ) * (p : ℝ)) := by ring
            _ ≤ (p : ℝ) * ((k : ℝ) * (2 * ((p - 2 * k : ℕ) : ℝ))) := by gcongr
            _ = (2 * (p : ℝ)) * ((k : ℝ) * ((p - 2 * k : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (p : ℝ)) *
                (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) := by gcongr
            _ = (disagreeCount (relabelTarget (π * τ.symm)) (relabelTarget π) : ℝ) *
                (2 * (p : ℝ)) := by ring
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hmul_eq : (k : ℝ) * (-(n : ℝ) / (2 * (p : ℝ))) =
            -(n : ℝ) * ((k : ℝ) / (2 * (p : ℝ))) := by ring
        rw [hmul_eq]
        nlinarith
      have hscard : (stratum k).card ≤ p ^ k :=
        (Finset.card_image_le).trans (card_perm_movedPoints_eq_le k)
      calc ∑ f ∈ stratum k, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))
          ≤ ∑ _f ∈ stratum k, ENNReal.ofReal (Real.exp (-(n : ℝ) / (2 * (p : ℝ))) ^ k) :=
            Finset.sum_le_sum hterm
        _ = ((stratum k).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(n : ℝ) / (2 * (p : ℝ))) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p ^ k : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(n : ℝ) / (2 * (p : ℝ))) ^ k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hscard) zero_le
        _ = ENNReal.ofReal ((p : ℝ) ^ k * Real.exp (-(n : ℝ) / (2 * (p : ℝ))) ^ k) := by
            rw [ENNReal.ofReal_mul (pow_nonneg hp_pos.le k), ← ENNReal.ofReal_natCast, Nat.cast_pow]
        _ = ENNReal.ofReal (r ^ k) := by rw [← mul_pow]
    have hbiUnion_le : ∀ (s : Finset ℕ),
        ∑ f ∈ s.biUnion stratum,
          ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) ≤
        ∑ k ∈ s, ∑ f ∈ stratum k,
          ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc ∑ f ∈ stratum a ∪ t.biUnion stratum,
              ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))
            ≤ (∑ f ∈ stratum a ∪ t.biUnion stratum,
                ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) +
              (∑ f ∈ stratum a ∩ t.biUnion stratum,
                ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) :=
              le_add_of_nonneg_right zero_le
          _ = (∑ f ∈ stratum a,
                ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) +
              (∑ f ∈ t.biUnion stratum,
                ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) :=
              Finset.sum_union_inter
          _ ≤ (∑ f ∈ stratum a,
                ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) +
              (∑ k ∈ t, ∑ f ∈ stratum k,
                ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) :=
              add_le_add le_rfl ih
    calc ∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))
        ≤ ∑ f ∈ (Finset.Icc 1 (p / 4)).biUnion stratum,
            ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) :=
          Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ k ∈ Finset.Icc 1 (p / 4),
            ∑ f ∈ stratum k,
              ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) :=
          hbiUnion_le _
      _ ≤ ∑ k ∈ Finset.Icc 1 (p / 4), ENNReal.ofReal (r ^ k) := Finset.sum_le_sum hstratum_le
      _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (p / 4), r ^ k) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hr0 k)]
      _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal (geom_sum_Icc_le hr0 hr_half (p / 4))
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal (by linarith)
  calc S {d | ∃ f ∈ H, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
      ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π))) :=
        hmain_le
    _ = (∑ f ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) +
          (∑ f ∈ Hclose, ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac f (relabelTarget π)))) :=
        hsplit_sum
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hfar_bound hclose_bound
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- Exact recovery corollary for zero-error ERM over `relabelHypothesisClass p`. -/
theorem erm_exact_recovery_bound (hp : 2 ≤ p) (π : Equiv.Perm (ZMod p)) {n : ℕ} (hn : n ≤ p * p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    (hS : Sampling.WithoutReplacement (relabelTask π) S)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p))
    (herm_mem : ∀ d, erm d ∈ relabelHypothesisClass p)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelTarget π (d i).1) →
      ∀ i, erm d (d i).1 = (d i).2) :
    S {d | erm d ≠ relabelTarget π} ≤ ENNReal.ofReal δ := by
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod p |
        (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ⊆
      {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨hreal, hne⟩
    exact ⟨erm d, herm_mem d, hne, herm_fit d hreal⟩
  have hfull : S {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π) hS,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = ∅ := by ext x; simp
    rw [hempty, measure_empty]
  have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod p | erm d ≠ relabelTarget π} ⊆
      {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ∪
        {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := by
    intro d hd
    by_cases hr : ∀ i, (d i).2 = relabelTarget π (d i).1
    · exact Or.inl ⟨hr, hd⟩
    · exact Or.inr hr
  calc S {d | erm d ≠ relabelTarget π}
      ≤ S ({d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ∪
            {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1}) := measure_mono hcov
    _ ≤ S {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} +
          S {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := measure_union_le _ _
    _ = S {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} := by
        rw [hfull, add_zero]
    _ ≤ S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal δ := distance_stratified_recovery_bound hp π hn hδ0 hδ1 hS hsample

end StratifiedUpperBound

/-! ## Section 3: Matching `Ω(p log p)` Missing-Symbol Lower Bound -/

section LowerBound

variable {p : ℕ} [NeZero p]

/-- For `p ≥ 5` and distinct `u ≠ v`, swapping `u` and `v` changes `relabelTarget π`. -/
theorem swap_relabelTarget_ne (hp : 5 ≤ p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v) :
    relabelTarget (Equiv.swap u v * π) ≠ relabelTarget π := by
  intro heq
  rw [relabelTarget_eq_iff] at heq
  obtain ⟨c, hc⟩ := heq
  let a : ZMod p := π.symm u
  let b : ZMod p := π.symm v
  have hab : a ≠ b := fun h => huv (π.symm.injective h)
  have hswap : ∀ x : ZMod p, Equiv.swap a b x = c.val * x := by
    intro x
    have h1 := hc x
    simp only [Equiv.Perm.mul_apply] at h1
    have h2 : π.symm (Equiv.swap u v (π x)) = Equiv.swap a b x := by
      by_cases hx1 : x = a
      · subst hx1; simp [a, b]
      by_cases hx2 : x = b
      · subst hx2; simp [a, b]
      have hpx1 : π x ≠ u := fun h => hx1 (by simp [a, ← h])
      have hpx2 : π x ≠ v := fun h => hx2 (by simp [b, ← h])
      rw [Equiv.swap_apply_of_ne_of_ne hpx1 hpx2, Equiv.symm_apply_apply,
        Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    exact h2.symm.trans h1
  let K : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => (c.val - 1) * x = 0)
  have hK_le : 2 * K.card ≤ p := by
    have hnotmem : a ∉ K := by
      rw [Finset.mem_filter]
      intro ⟨_, hka⟩
      have ha := hswap a
      rw [Equiv.swap_apply_left] at ha
      have hsub : (c.val - 1) * a = b - a := by rw [sub_mul, one_mul, ← ha]
      rw [hka] at hsub
      exact hab (sub_eq_zero.mp hsub.symm).symm
    let Kshift : Finset (ZMod p) := K.image (fun x => x + a)
    have hdisj : Disjoint K Kshift := by
      rw [Finset.disjoint_left]
      intro y hyK hyS
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hyS
      have hkx : (c.val - 1) * x = 0 := (Finset.mem_filter.mp hxK).2
      have hky : (c.val - 1) * (x + a) = 0 := (Finset.mem_filter.mp hyK).2
      have hka : (c.val - 1) * a = 0 := by rw [mul_add, hkx, zero_add] at hky; exact hky
      exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hka⟩)
    have hKshift_card : Kshift.card = K.card :=
      Finset.card_image_of_injective K (add_left_injective a)
    calc 2 * K.card = K.card + Kshift.card := by omega
      _ = (K ∪ Kshift).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
      _ = p := by rw [Finset.card_univ, ZMod.card]
  have hK_ge : p - 2 ≤ K.card := by
    have hsub : (Finset.univ \ ({a, b} : Finset (ZMod p))) ⊆ K := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      have hfx := hswap x
      rw [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2] at hfx
      rw [sub_mul, one_mul, ← hfx, sub_self]
    calc p - 2 = (Finset.univ : Finset (ZMod p)).card - ({a, b} : Finset (ZMod p)).card := by
          rw [Finset.card_univ, ZMod.card, Finset.card_pair hab]
      _ ≤ (Finset.univ \ ({a, b} : Finset (ZMod p))).card := Finset.le_card_sdiff _ _
      _ ≤ K.card := Finset.card_le_card hsub
  omega

/-- Pairs `(a, b) ∈ ZMod p × ZMod p` touching symbol `u` in either input or output under `π`. -/
def touchSet (π : Equiv.Perm (ZMod p)) (u : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun q : ZMod p × ZMod p => q.1 = u ∨ q.2 = u ∨ relabelTarget π q = u)

/-- Missing-symbol indistinguishability: if neither `u` nor `v` appears in inputs or labels of `x`,
swapping `u` and `v` agrees identically on `x`. -/
theorem swap_agrees_on_missing_symbols {n : ℕ} (π : Equiv.Perm (ZMod p)) {u v : ZMod p}
    (x : Fin n → ZMod p × ZMod p)
    (hu : ∀ i, x i ∉ touchSet π u) (hv : ∀ i, x i ∉ touchSet π v) :
    ∀ i : Fin n, relabelTarget (Equiv.swap u v * π) (x i) = relabelTarget π (x i) := by
  intro i
  have hui := hu i
  have hvi := hv i
  simp only [touchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hui hvi
  rw [relabelTarget_mul, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hui.1 hvi.1,
    Equiv.swap_apply_of_ne_of_ne hui.2.1 hvi.2.1,
    Equiv.swap_apply_of_ne_of_ne hui.2.2 hvi.2.2]

/-- Every non-identity symbol `u ≠ π 0` is touched by exactly `3 * p - 3` pairs in `(ZMod p)²`. -/
theorem card_touchSet_eq (π : Equiv.Perm (ZMod p)) {u : ZMod p} (hu : u ≠ π 0) :
    (touchSet π u).card = 3 * p - 3 := by
  let a₀ : ZMod p := π.symm u
  have ha0 : a₀ ≠ 0 := fun h => hu (by
    calc u = π (π.symm u) := (π.apply_symm_apply u).symm
      _ = π 0 := by rw [← h])
  have hbij : (touchSet π u).card =
      (Finset.univ.filter (fun q : ZMod p × ZMod p => q.1 = a₀ ∨ q.2 = a₀ ∨ q.1 + q.2 = a₀)).card := by
    refine Finset.card_bij (fun q _ => (π.symm q.1, π.symm q.2)) ?_ ?_ ?_
    · intro q hq
      rw [touchSet, Finset.mem_filter] at hq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hq.2 with h1 | h2 | h3
      · exact Or.inl (congrArg π.symm h1)
      · exact Or.inr (Or.inl (congrArg π.symm h2))
      · exact Or.inr (Or.inr (by simpa [relabelTarget, a₀] using congrArg π.symm h3))
    · intro q₁ _ q₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (π.symm.injective h1) (π.symm.injective h2)
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(π q.1, π q.2), ?_, by simp⟩
      rw [touchSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hq.2 with h1 | h2 | h3
      · exact Or.inl (by simp [a₀, h1])
      · exact Or.inr (Or.inl (by simp [a₀, h2]))
      · exact Or.inr (Or.inr (by simp [relabelTarget, a₀, h3]))
  rw [hbij]
  let S1 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun y : ZMod p => (a₀, y))
  let S2 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, a₀))
  let S3 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, a₀ - x))
  have hunion : Finset.univ.filter (fun q : ZMod p × ZMod p => q.1 = a₀ ∨ q.2 = a₀ ∨ q.1 + q.2 = a₀) =
      S1 ∪ S2 ∪ S3 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, S1, S2, S3, Prod.mk.injEq]
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inl (Or.inl ⟨y, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, rfl, rfl⟩)
      · exact Or.inr ⟨x, rfl, (eq_sub_of_add_eq' h).symm⟩
    · rintro ((⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩) | ⟨z, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by ring))
  have hS1 : S1.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ, ZMod.card]
  have hS2 : S2.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ, ZMod.card]
  have hS3 : S3.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ, ZMod.card]
  have h12 : S1 ∩ S2 = {(a₀, a₀)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      S1, S2, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨a₀, rfl, rfl⟩, ⟨a₀, rfl, rfl⟩⟩
  have h12_3 : (S1 ∪ S2) ∩ S3 = {(a₀, 0), (0, a₀)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, S1, S2, S3, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, rfl, rfl⟩ | ⟨_, rfl, h⟩, ⟨w, rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, sub_self a₀⟩
      · exact Or.inr ⟨sub_eq_self.mp h.symm, h.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl ⟨0, rfl, rfl⟩, ⟨a₀, rfl, sub_self a₀⟩⟩
      · exact ⟨Or.inr ⟨0, rfl, rfl⟩, ⟨0, rfl, sub_zero a₀⟩⟩
  have hne_pair : ((a₀, (0 : ZMod p)) : ZMod p × ZMod p) ≠ (0, a₀) := fun h =>
    ha0 (Prod.mk.inj h).1
  have h12_card : (S1 ∪ S2).card = 2 * p - 1 := by
    have h := Finset.card_union_add_card_inter S1 S2
    rw [hS1, hS2, h12, Finset.card_singleton] at h
    omega
  have h123_card : (S1 ∪ S2 ∪ S3).card = 3 * p - 3 := by
    have h := Finset.card_union_add_card_inter (S1 ∪ S2) S3
    rw [h12_card, hS3, h12_3, Finset.card_pair hne_pair] at h
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have hp1 : p = 1 := by have := NeZero.ne p; omega
      subst hp1
      exact ha0 (Subsingleton.elim a₀ 0)
    omega
  rw [hunion, h123_card]

/-- Any two distinct symbols `u ≠ v` share at most `6` pairs in `touchSet π u ∩ touchSet π v`. -/
theorem card_touchSet_inter_le (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v) :
    (touchSet π u ∩ touchSet π v).card ≤ 6 := by
  let a : ZMod p := π.symm u
  let b : ZMod p := π.symm v
  let cand : Finset (ZMod p × ZMod p) :=
    {(π a, π b), (π a, π (b - a)), (π b, π a), (π (b - a), π a), (π b, π (a - b)), (π (a - b), π b)}
  have hsub : touchSet π u ∩ touchSet π v ⊆ cand := by
    intro q hq
    rcases q with ⟨x, y⟩
    rw [Finset.mem_inter, touchSet, touchSet, Finset.mem_filter, Finset.mem_filter] at hq
    have hxu : x = u → π.symm x = a := fun h => by simp [a, h]
    have hyu : y = u → π.symm y = a := fun h => by simp [a, h]
    have hxyu : relabelTarget π (x, y) = u → π.symm x + π.symm y = a := fun h => by
      simpa [relabelTarget, a] using congrArg π.symm h
    have hxv : x = v → π.symm x = b := fun h => by simp [b, h]
    have hyv : y = v → π.symm y = b := fun h => by simp [b, h]
    have hxyv : relabelTarget π (x, y) = v → π.symm x + π.symm y = b := fun h => by
      simpa [relabelTarget, b] using congrArg π.symm h
    have hpair : ∀ s t : ZMod p, π.symm x = s → π.symm y = t → (x, y) = (π s, π t) := by
      intro s t hs ht
      exact Prod.ext (by rw [← hs, π.apply_symm_apply]) (by rw [← ht, π.apply_symm_apply])
    rcases hq.1.2 with h1 | h1 | h1 <;> rcases hq.2.2 with h2 | h2 | h2
    · exact absurd (h1.symm.trans h2) huv
    · rw [hpair a b (hxu h1) (hyv h2)]; simp [cand]
    · have hy : π.symm y = b - a := eq_sub_of_add_eq' (by rw [← hxu h1]; exact hxyv h2)
      rw [hpair a (b - a) (hxu h1) hy]; simp [cand]
    · rw [hpair b a (hxv h2) (hyu h1)]; simp [cand]
    · exact absurd (h1.symm.trans h2) huv
    · have hx : π.symm x = b - a := eq_sub_of_add_eq (by rw [← hyu h1]; exact hxyv h2)
      rw [hpair (b - a) a hx (hyu h1)]; simp [cand]
    · have hy : π.symm y = a - b := eq_sub_of_add_eq' (by rw [← hxv h2]; exact hxyu h1)
      rw [hpair b (a - b) (hxv h2) hy]; simp [cand]
    · have hx : π.symm x = a - b := eq_sub_of_add_eq (by rw [← hyv h2]; exact hxyu h1)
      rw [hpair (a - b) b hx (hyv h2)]; simp [cand]
    · exact absurd (h1.symm.trans h2) huv
  have hcand_le : cand.card ≤ 6 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  exact (Finset.card_le_card hsub).trans hcand_le

/-- Exact negative correlation under without-replacement sampling for avoiding `s ≥ 2t - 6` pairs. -/
theorem descFactorial_neg_corr {modP sampleN avoidCard : ℕ} (hp : 6 ≤ modP)
    (hn : sampleN ≤ modP * modP)
    (hs1 : 2 * (3 * modP - 3) - 6 ≤ avoidCard) (hs2 : avoidCard ≤ modP * modP) :
    ((modP * modP - avoidCard).descFactorial sampleN : ℝ) /
        ((modP * modP).descFactorial sampleN : ℝ) ≤
      (((modP * modP - (3 * modP - 3)).descFactorial sampleN : ℝ) /
        ((modP * modP).descFactorial sampleN : ℝ)) ^ 2 := by
  let N : ℕ := modP * modP
  let t : ℕ := 3 * modP - 3
  have ht_le : t ≤ N := by
    have h6 : 6 * modP ≤ modP * modP := Nat.mul_le_mul_right modP hp
    dsimp only [N, t]; omega
  induction sampleN with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hn
    have ih' := ih hm
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hn))
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, mul_div_mul_comm, mul_pow]
    by_cases hms : m < N - avoidCard
    · have hmt : m < N - t := by omega
      have hfac : ((N - avoidCard - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) ≤
          (((N - t - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hNm_pos (pow_pos hNm_pos 2)]
        have h1 : ((N - avoidCard - m : ℕ) : ℝ) = (N : ℝ) - (avoidCard : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hms), Nat.cast_sub hs2]
        have h2 : ((N - t - m : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hmt), Nat.cast_sub ht_le]
        have h3 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm
        rw [h1, h2, h3]
        have hsR : 2 * (t : ℝ) - 6 ≤ (avoidCard : ℝ) := by
          have hnat : 2 * t ≤ avoidCard + 6 := by omega
          have hR : 2 * (t : ℝ) ≤ (avoidCard : ℝ) + 6 := by exact_mod_cast hnat
          linarith
        have h6N : 6 * ((N : ℝ) - (m : ℝ)) ≤ (t : ℝ) ^ 2 := by
          have hN_eq : (N : ℝ) = (modP : ℝ) * (modP : ℝ) := by exact_mod_cast rfl
          have ht_eq : (t : ℝ) = 3 * (modP : ℝ) - 3 := by
            have h3p : 3 ≤ 3 * modP := by omega
            simpa [t] using (Nat.cast_sub (R := ℝ) h3p)
          have hp6 : (6 : ℝ) ≤ (modP : ℝ) := by exact_mod_cast hp
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          rw [hN_eq, ht_eq]
          nlinarith
        have hNm0 : 0 ≤ (N : ℝ) - (m : ℝ) := by
          have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
          linarith
        nlinarith
      exact mul_le_mul hfac ih' (by positivity) (by positivity)
    · have hzero : N - avoidCard - m = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hms)
      rw [hzero, Nat.cast_zero, zero_div, zero_mul]
      positivity

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos (2 * x))]
  linarith

/-- Exponential lower bound on the without-replacement survival probability of a touch set. -/
theorem descFactorial_touchSet_ge_exp {modP sampleN : ℕ} (hp : 12 ≤ modP)
    (hn : 2 * sampleN ≤ modP * modP) :
    Real.exp (-12 * (sampleN : ℝ) / (modP : ℝ)) ≤
      (((modP * modP - (3 * modP - 3)).descFactorial sampleN : ℝ) /
        ((modP * modP).descFactorial sampleN : ℝ)) := by
  let N : ℕ := modP * modP
  let t : ℕ := 3 * modP - 3
  have hp_pos : (0 : ℝ) < (modP : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_le : t ≤ N := by
    have h12 : 12 * modP ≤ modP * modP := Nat.mul_le_mul_right modP hp
    dsimp only [N, t]; omega
  have hstep_exp : Real.exp (-12 / (modP : ℝ)) ≤ 1 - 6 / (modP : ℝ) := by
    have hx0 : 0 ≤ 6 / (modP : ℝ) := by positivity
    have hx1 : 6 / (modP : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have : (12 : ℝ) ≤ (modP : ℝ) := by exact_mod_cast hp
      linarith
    have h := exp_neg_two_mul_le_one_sub hx0 hx1
    simpa [show -2 * (6 / (modP : ℝ)) = -12 / (modP : ℝ) by ring] using h
  have hpow : (1 - 6 / (modP : ℝ)) ^ sampleN ≤
      ((N - t).descFactorial sampleN : ℝ) / (N.descFactorial sampleN : ℝ) := by
    induction sampleN with
    | zero => simp
    | succ m ih =>
      have hm2 : 2 * m ≤ N := by omega
      have ih' := ih hm2
      have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega))
      have hmt : m < N - t := by
        have h12 : 12 * modP ≤ modP * modP := Nat.mul_le_mul_right modP hp
        have h1 : 2 * t < N := by dsimp only [N, t]; omega
        omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, pow_succ']
      have hfac : 1 - 6 / (modP : ℝ) ≤ ((N - t - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) := by
        rw [le_div_iff₀ hNm_pos]
        have h1 : ((N - t - m : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hmt), Nat.cast_sub ht_le]
        have h2 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [h1, h2]
        have hhalf : (modP : ℝ) * (modP : ℝ) / 2 ≤ (N : ℝ) - (m : ℝ) := by
          have hnat : modP * modP ≤ 2 * (N - m) := by omega
          have hR : (modP : ℝ) * (modP : ℝ) ≤ 2 * ((N : ℝ) - (m : ℝ)) := by
            have hR1 : ((modP * modP : ℕ) : ℝ) ≤ ((2 * (N - m) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hR1
            simpa using hR1
          linarith
        have htR : (t : ℝ) ≤ 3 * (modP : ℝ) := by
          have : t ≤ 3 * modP := by omega
          exact_mod_cast this
        have h6 : (t : ℝ) ≤ 6 / (modP : ℝ) * ((N : ℝ) - (m : ℝ)) := by
          calc (t : ℝ) ≤ 3 * (modP : ℝ) := htR
            _ = 6 / (modP : ℝ) * ((modP : ℝ) * (modP : ℝ) / 2) := by
                field_simp [hp_pos.ne']; ring
            _ ≤ 6 / (modP : ℝ) * ((N : ℝ) - (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
        nlinarith
      have hbase_nn : 0 ≤ 1 - 6 / (modP : ℝ) := by
        have : (12 : ℝ) ≤ (modP : ℝ) := by exact_mod_cast hp
        rw [sub_nonneg, div_le_one hp_pos]
        linarith
      exact mul_le_mul hfac ih' (pow_nonneg hbase_nn m) (by positivity)
  calc Real.exp (-12 * (sampleN : ℝ) / (modP : ℝ))
      = (Real.exp (-12 / (modP : ℝ))) ^ sampleN := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - 6 / (modP : ℝ)) ^ sampleN := pow_le_pow_left₀ (Real.exp_nonneg _) hstep_exp sampleN
    _ ≤ ((N - t).descFactorial sampleN : ℝ) / (N.descFactorial sampleN : ℝ) := hpow

/-- **Matching `Ω(p log p)` coupon-collector / missing-symbol lower bound:** for `p ≥ 17` and
`n ≤ (p / 24) * log (p - 1)`, under `Sampling.WithoutReplacement (relabelTask π) S`, with
probability at least `1 / 2` a distinct hypothesis agrees 100% with `relabelTarget π` on the
entire training sample. -/
theorem relabel_recovery_lower_bound_missing_symbol (hp : 17 ≤ p)
    (π : Equiv.Perm (ZMod p)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ))
    {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    (hS : Sampling.WithoutReplacement (relabelTask π) S) :
    ENNReal.ofReal (1 / 2) ≤
      S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_le : 2 * n ≤ p * p := by
    have hlog_lt : Real.log ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      have h1 : ((p - 1 : ℕ) : ℝ) ≤ Real.exp (p : ℝ) := by
        have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
          have : p - 1 ≤ p + 1 := by omega
          exact_mod_cast this
        exact hle.trans (Real.add_one_le_exp (p : ℝ))
      have h2 := Real.log_le_log hp1_pos h1
      rwa [Real.log_exp] at h2
    have hR : 2 * (n : ℝ) ≤ (p : ℝ) * (p : ℝ) := by nlinarith
    exact_mod_cast hR
  have hn_le : n ≤ p * p := by omega
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  let S0 : Finset (ZMod p) := Finset.univ.erase (π 0)
  have hS0_card : S0.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let Ω : Finset (Fin n → ZMod p × ZMod p) :=
    Finset.univ.filter (fun x => Function.Injective x)
  have hΩ_card : Ω.card = (p * p).descFactorial n := by
    rw [← hXcard]
    convert card_injective_fin n
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn_le)
  let absent : ZMod p → (Fin n → ZMod p × ZMod p) → Prop :=
    fun u x => ∀ i : Fin n, x i ∉ touchSet π u
  let W : (Fin n → ZMod p × ZMod p) → ℕ :=
    fun x => (S0.filter (fun u => absent u x)).card
  have hmeas_ambig :
      MeasurableSet {d : Fin n → (ZMod p × ZMod p) × ZMod p |
        ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
    (Set.toFinite _).measurableSet
  have hpre_sub : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} ⊆
      (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
        {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have h1lt : 1 < (S0.filter (fun u => absent u x)).card := by dsimp only [W] at hx; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    have hu_abs : absent u x := (Finset.mem_filter.mp hu).2
    have hv_abs : absent v x := (Finset.mem_filter.mp hv).2
    refine ⟨relabelTarget (Equiv.swap u v * π), ⟨Equiv.swap u v * π, rfl⟩,
      swap_relabelTarget_ne (by omega) π huv, ?_⟩
    intro i
    exact swap_agrees_on_missing_symbols π x hu_abs hv_abs i
  let q : ℝ := (((p * p - (3 * p - 3)).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))
  have hsingle : ∀ u ∈ S0,
      ((Ω.filter (fun x => absent u x)).card : ℝ) / (Ω.card : ℝ) = q := by
    intro u hu
    have hu_ne : u ≠ π 0 := (Finset.mem_erase.mp hu).1
    have hcnt : (Ω.filter (fun x => absent u x)).card = (p * p - (3 * p - 3)).descFactorial n := by
      have heq : Ω.filter (fun x => absent u x) =
          Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p =>
            Function.Injective x ∧ ∀ i, x i ∉ touchSet π u) := by ext x; simp [Ω, absent]
      rw [heq, ← hXcard, ← card_touchSet_eq π hu_ne]
      convert card_injective_fin_avoid n (touchSet π u)
    rw [hcnt, hΩ_card]
  have hpair : ∀ u ∈ S0, ∀ v ∈ S0, u ≠ v →
      ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) / (Ω.card : ℝ) ≤ q ^ 2 := by
    intro u hu v hv huv
    have hu_ne : u ≠ π 0 := (Finset.mem_erase.mp hu).1
    have hv_ne : v ≠ π 0 := (Finset.mem_erase.mp hv).1
    let E : Finset (ZMod p × ZMod p) := touchSet π u ∪ touchSet π v
    have hcnt : (Ω.filter (fun x => absent u x ∧ absent v x)).card =
        (p * p - E.card).descFactorial n := by
      have heq : Ω.filter (fun x => absent u x ∧ absent v x) =
          Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p =>
            Function.Injective x ∧ ∀ i, x i ∉ E) := by
        ext x
        simp only [Ω, absent, E, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or]
        constructor
        · rintro ⟨hinj, h1, h2⟩; exact ⟨hinj, fun i => ⟨h1 i, h2 i⟩⟩
        · rintro ⟨hinj, h⟩; exact ⟨hinj, fun i => (h i).1, fun i => (h i).2⟩
      rw [heq, ← hXcard]
      convert card_injective_fin_avoid n E
    have hE_ge : 2 * (3 * p - 3) - 6 ≤ E.card := by
      have h1 : E.card + (touchSet π u ∩ touchSet π v).card =
          (touchSet π u).card + (touchSet π v).card :=
        Finset.card_union_add_card_inter (touchSet π u) (touchSet π v)
      have h2 := card_touchSet_eq π hu_ne
      have h3 := card_touchSet_eq π hv_ne
      have h4 := card_touchSet_inter_le π huv
      omega
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    rw [hcnt, hΩ_card]
    exact descFactorial_neg_corr (by omega) hn_le hE_ge hE_le
  let μ : ℝ := ((p - 1 : ℕ) : ℝ) * q
  have hsum1 : ∑ x ∈ Ω, (W x : ℝ) = (Ω.card : ℝ) * μ := by
    have h1 : ∑ x ∈ Ω, (W x : ℝ) =
        ∑ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) := by
      have hW_ind : ∀ x : Fin n → ZMod p × ZMod p,
          (W x : ℝ) = ∑ u ∈ S0, (if absent u x then (1 : ℝ) else 0) := fun x => by
        dsimp only [W]; rw [Finset.sum_boole]
      simp_rw [hW_ind]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole]
    rw [h1]
    have hterm : ∀ u ∈ S0, ((Ω.filter (fun x => absent u x)).card : ℝ) = (Ω.card : ℝ) * q := by
      intro u hu
      have hs := hsingle u hu
      rw [div_eq_iff hΩ_pos.ne'] at hs
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS0_card, nsmul_eq_mul]
    ring
  have hsum2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) ≤ (Ω.card : ℝ) * (μ + μ ^ 2) := by
    have h2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) =
        ∑ u ∈ S0, ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) := by
      have hWsq : ∀ x : Fin n → ZMod p × ZMod p,
          (W x : ℝ) ^ 2 =
            ∑ u ∈ S0, ∑ v ∈ S0, (if absent u x ∧ absent v x then (1 : ℝ) else 0) := by
        intro x
        have hW_ind : (W x : ℝ) = ∑ u ∈ S0, (if absent u x then (1 : ℝ) else 0) := by
          dsimp only [W]; rw [Finset.sum_boole]
        rw [sq, hW_ind, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : absent u x <;> by_cases hv : absent v x <;> simp [hu, hv]
      simp_rw [hWsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_boole]
    rw [h2]
    have hinner : ∀ u ∈ S0,
        ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
          (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := by
      intro u hu
      have hterm : ∀ v ∈ S0,
          ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
            (if v = u then (Ω.card : ℝ) * q else (Ω.card : ℝ) * q ^ 2) := by
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, and_self]
          have hs := hsingle v hv
          rw [div_eq_iff hΩ_pos.ne'] at hs
          linarith
        · simp only [hvu, ↓reduceIte]
          have hp' := hpair u hu v hv (Ne.symm hvu)
          rw [div_le_iff₀ hΩ_pos] at hp'
          linarith
      calc ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
          ≤ ∑ v ∈ S0, (if v = u then (Ω.card : ℝ) * q else (Ω.card : ℝ) * q ^ 2) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ v ∈ S0, ((if v = u then (Ω.card : ℝ) * q else 0) + (Ω.card : ℝ) * q ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hvu : v = u
            · simp only [hvu, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
            · simp only [hvu, ↓reduceIte, zero_add, le_refl]
        _ = (∑ v ∈ S0, if v = u then (Ω.card : ℝ) * q else 0) +
              ∑ _v ∈ S0, (Ω.card : ℝ) * q ^ 2 := Finset.sum_add_distrib
        _ = (Ω.card : ℝ) * q + (S0.card : ℝ) * ((Ω.card : ℝ) * q ^ 2) := by
            rw [Finset.sum_ite_eq' S0 u, ite_eq_left_iff.mpr (fun h => absurd hu h),
              Finset.sum_const, nsmul_eq_mul]
        _ = (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := by rw [hS0_card]; ring
    calc ∑ u ∈ S0, ∑ v ∈ S0, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
        ≤ ∑ _u ∈ S0, (Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2) := Finset.sum_le_sum hinner
      _ = (S0.card : ℝ) * ((Ω.card : ℝ) * (q + ((p - 1 : ℕ) : ℝ) * q ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * (μ + μ ^ 2) := by rw [hS0_card]; dsimp only [μ]; ring
  have hμ_ge4 : 4 ≤ μ := by
    have hq_ge : Real.exp (-12 * (n : ℝ) / (p : ℝ)) ≤ q :=
      descFactorial_touchSet_ge_exp (by omega) h2n_le
    have harg : -((1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ)) ≤ -12 * (n : ℝ) / (p : ℝ) := by
      have h1 : 12 * (n : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hp_pos]; linarith
      have hneg : -12 * (n : ℝ) / (p : ℝ) = -(12 * (n : ℝ) / (p : ℝ)) := by ring
      rw [hneg]; linarith
    have hq_sqrt : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ q := by
      calc 1 / Real.sqrt ((p - 1 : ℕ) : ℝ)
          = Real.exp (-((1 / 2 : ℝ) * Real.log ((p - 1 : ℕ) : ℝ))) := by
            rw [Real.exp_neg, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hp1_pos,
              Real.sqrt_eq_rpow, one_div]
        _ ≤ Real.exp (-12 * (n : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ ≤ q := hq_ge
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      have h16 : (16 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : 16 ≤ p - 1 := by omega
        exact_mod_cast this
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h16
    calc (4 : ℝ) ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := hsqrt_ge4
      _ = ((p - 1 : ℕ) : ℝ) * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
          have hsq : Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) =
              ((p - 1 : ℕ) : ℝ) := Real.mul_self_sqrt hp1_pos.le
          have hspos : 0 < Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hp1_pos
          field_simp [hspos.ne']
          linarith
      _ ≤ ((p - 1 : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_left hq_sqrt hp1_pos.le
  have hvar : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    have hexpand : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 =
        (∑ x ∈ Ω, (W x : ℝ) ^ 2) - 2 * μ * (∑ x ∈ Ω, (W x : ℝ)) + (Ω.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ x : Fin n → ZMod p × ZMod p,
          ((W x : ℝ) - μ) ^ 2 = (W x : ℝ) ^ 2 - 2 * μ * (W x : ℝ) + μ ^ 2 := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum1]
    linarith
  let Ωbad : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => W x ≤ 1)
  let Ωgood : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => 2 ≤ W x)
  have hpart_Ω : Ωbad.card + Ωgood.card = Ω.card := by
    have hnot : Ωgood = Ω.filter (fun x => ¬ W x ≤ 1) := by
      ext x; simp only [Ωgood, Finset.mem_filter]; constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩)
    rw [hnot]
    exact Finset.card_filter_add_card_filter_not _
  have hcheb : (Ωbad.card : ℝ) * (μ - 1) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    calc (Ωbad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _x ∈ Ωbad, (μ - 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ωbad, ((W x : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hw1 : (W x : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hx).2
          have hdiff : μ - 1 ≤ μ - (W x : ℝ) := by linarith
          have hsq : (μ - 1) ^ 2 ≤ (μ - (W x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdiff 2
          linarith [show ((W x : ℝ) - μ) ^ 2 = (μ - (W x : ℝ)) ^ 2 by ring]
      _ ≤ ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (Ω.card : ℝ) * μ := hvar
  have hhalf_good : (1 / 2 : ℝ) ≤ (Ωgood.card : ℝ) / (Ω.card : ℝ) := by
    have h2μ : 2 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    have hbad2 : 2 * (Ωbad.card : ℝ) ≤ (Ω.card : ℝ) := by
      have h1 : (Ωbad.card : ℝ) * (2 * μ) ≤ (Ω.card : ℝ) * μ :=
        (mul_le_mul_of_nonneg_left h2μ (Nat.cast_nonneg _)).trans hcheb
      have hμ_pos : 0 < μ := by linarith
      nlinarith
    have hpartR : (Ωbad.card : ℝ) + (Ωgood.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart_Ω
    rw [le_div_iff₀ hΩ_pos]
    linarith
  rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π) hS,
    Measure.map_apply (measurable_of_countable _) hmeas_ambig]
  have hprob_good :
      uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x} {x | 2 ≤ W x} =
        ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := by
    have hΩ_set : {x : Fin n → ZMod p × ZMod p | Function.Injective x} = (Ω : Set _) := by
      ext x; simp [Ω]
    have hInter : {x : Fin n → ZMod p × ZMod p | Function.Injective x} ∩ {x | 2 ≤ W x} =
        (Ωgood : Set _) := by ext x; simp [Ωgood, Ω]
    rw [uniformOn, cond_apply (Set.toFinite _).measurableSet, hInter, hΩ_set,
      Measure.count_apply_finset, Measure.count_apply_finset,
      ENNReal.ofReal_div_of_pos hΩ_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm]
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := ENNReal.ofReal_le_ofReal hhalf_good
    _ = uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x} {x | 2 ≤ W x} :=
        hprob_good.symm
    _ ≤ uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}
          ((fun x i => (x i, relabelTarget π (x i))) ⁻¹'
            {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}) :=
        measure_mono hpre_sub

end LowerBound

/-! ## Section 4: Stage 2/3 Spine `TheoremFamily` & Kernel-Checked `Dominates` -/

section Families

variable {p : ℕ} [NeZero p]

private theorem withoutReplacement_of_task_eq {n : ℕ}
    {π₁ π₂ : Equiv.Perm (ZMod p)} {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    (hS : Sampling.WithoutReplacement (relabelTask π₁) S)
    (hπ : relabelTask π₁ = relabelTask π₂) :
    Sampling.WithoutReplacement (relabelTask π₂) S := by
  unfold Sampling.WithoutReplacement at hS ⊢
  have hlab : Sampling.labelled (n := n) (relabelTask π₁) = Sampling.labelled (relabelTask π₂) := by
    funext x
    unfold Sampling.labelled
    simp only [hπ]
  rwa [← hlab]

/-- `TheoremFamily`: distributional identifiability of the task kernel on `relabelRegion`. -/
def relabelIdentifiableFamily (O Θ U : Type*) [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∀ s' ∈ relabelRegion p O Θ U n, s.sampling = s'.sampling → s.world.task = s'.world.task
  family := .identifiability
  signature :=
    { observable := .identifiability
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := identifiable_relabelTask_region hn1 hn2

/-- `TheoremFamily`: distributional identifiability of the task kernel on `exactRegion`. -/
def exactIdentifiableFamily (O Θ U : Type*) [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := exactRegion p O Θ U n
  conclusion := fun s =>
    ∀ s' ∈ exactRegion p O Θ U n, s.sampling = s'.sampling → s.world.task = s'.world.task
  family := .identifiability
  signature :=
    { observable := .identifiability
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun s hs s' hs' hEq =>
    identifiable_relabelTask_region hn1 hn2 s
      (exactRegion_subset_relabelRegion p O Θ U n hs) s'
      (exactRegion_subset_relabelRegion p O Θ U n hs') hEq

/-- Kernel-checked dominance: task identifiability on `relabelRegion` dominates `exactRegion`. -/
theorem relabelIdentifiable_dominates_exact (O Θ U : Type*) [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    Dominates (relabelIdentifiableFamily (p := p) O Θ U hn1 hn2).toClaimSpec
      (exactIdentifiableFamily (p := p) O Θ U hn1 hn2).toClaimSpec :=
  ⟨exactRegion_subset_relabelRegion p O Θ U n,
   fun _ _ h s' hs' hEq => h s' (exactRegion_subset_relabelRegion p O Θ U n hs') hEq⟩

/-- `TheoremFamily`: sharp `Θ(p log p)` distance-stratified recovery upper bound on `relabelRegion`. -/
def relabelStratifiedRecoveryFamily (O Θ U : Type*) [MeasurableSpace U]
    (hp : 2 ≤ p) {n : ℕ} (hn : n ≤ p * p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∀ π : Equiv.Perm (ZMod p), s.world.task = relabelTask π →
      s.sampling {d | ∃ f ∈ relabelHypothesisClass p,
        f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨_, π₀, htask₀, hgw₀⟩ π htask
    have hπ : relabelTask π₀ = relabelTask π := htask₀.symm.trans htask
    have hS : Sampling.WithoutReplacement (relabelTask π) s.sampling :=
      withoutReplacement_of_task_eq hgw₀.withoutReplacement hπ
    exact distance_stratified_recovery_bound hp π hn hδ0 hδ1 hS hsample

/-- `TheoremFamily`: `Θ(p log p)` distance-stratified recovery upper bound specialized to `exactRegion`. -/
def exactStratifiedRecoveryFamily (O Θ U : Type*) [MeasurableSpace U]
    (hp : 2 ≤ p) {n : ℕ} (hn : n ≤ p * p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := exactRegion p O Θ U n
  conclusion := fun s =>
    s.sampling {d | ∃ f ∈ relabelHypothesisClass p,
      f ≠ addTarget p ∧ ∀ i, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    intro s hs
    have h := (relabelStratifiedRecoveryFamily (p := p) O Θ U hp hn hδ0 hδ1 hsample).proved s
      (exactRegion_subset_relabelRegion p O Θ U n hs) 1 (by rw [relabelTask_one]; exact hs.2.1)
    simpa [relabelTarget_one] using h

/-- Kernel-checked dominance: stratified recovery on `relabelRegion` dominates `exactRegion`. -/
theorem relabelStratifiedRecovery_dominates_exact (O Θ U : Type*) [MeasurableSpace U]
    (hp : 2 ≤ p) {n : ℕ} (hn : n ≤ p * p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    Dominates (relabelStratifiedRecoveryFamily (p := p) O Θ U hp hn hδ0 hδ1 hsample).toClaimSpec
      (exactStratifiedRecoveryFamily (p := p) O Θ U hp hn hδ0 hδ1 hsample).toClaimSpec :=
  ⟨exactRegion_subset_relabelRegion p O Θ U n,
   fun s hs h => by
     have h1 := h 1 (by rw [relabelTask_one]; exact hs.2.1)
     dsimp only [exactStratifiedRecoveryFamily]
     simpa [relabelTarget_one] using h1⟩

/-- `TheoremFamily`: matching `Ω(p log p)` missing-symbol ambiguity lower bound on `relabelRegion`. -/
def relabelMissingSymbolLowerFamily (O Θ U : Type*) [MeasurableSpace U]
    (hp : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∀ π : Equiv.Perm (ZMod p), s.world.task = relabelTask π →
      ENNReal.ofReal (1 / 2) ≤ s.sampling {d | ∃ f ∈ relabelHypothesisClass p,
        f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .lower }
  proved := by
    rintro s ⟨_, π₀, htask₀, hgw₀⟩ π htask
    have hπ : relabelTask π₀ = relabelTask π := htask₀.symm.trans htask
    have hS : Sampling.WithoutReplacement (relabelTask π) s.sampling :=
      withoutReplacement_of_task_eq hgw₀.withoutReplacement hπ
    exact relabel_recovery_lower_bound_missing_symbol hp π hn_small hS

end Families

end OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd
