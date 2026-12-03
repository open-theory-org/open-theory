import Assumptions.Instances.RelabelledModularAddition
import Bridge.Tester
import Bridge.Transfer
import Mathlib.GroupTheory.OrderOfElement

/-! # `π`-Invariant Group-Law Bridge Tester (`M3-A4`)

Standard BLR additivity (`Bridge.Basic.linearityCheck`) depends on the known labelling of `ZMod p`
and fails under an unknown token permutation `π ∈ Equiv.Perm (ZMod p)`
(`blr_linearityCheck_fails_under_relabel`).

This module constructs purely **`π`-invariant** local group-law checks for any binary operation
`f : ZMod p × ZMod p → ZMod p`:

* `commCheck f (a, b)`: `f (a, b) = f (b, a)`
* `assocCheck f (a, b, c)`: `f (f (a, b), c) = f (a, f (b, c))`
* `leftCancelCheck f (a, b, c)`: `f (a, b) = f (a, c) → b = c`
* `relabelGroupCheck f q`: conjunction of commutativity, associativity, and left cancellation.

Key results:
1. **Exact `π`-invariance:** conjugation `conjugateOp π f (a, b) = π (f (π.symm a, π.symm b))`
   preserves every check point-by-point (`commCheck_relabel_invariant`,
   `assocCheck_relabel_invariant`, `leftCancelCheck_relabel_invariant`,
   `relabelGroupCheck_relabel_invariant`) and leaves uniform violation rates strictly invariant
   (`rej_relabelGroupCheck_conjugateOp`).
2. **Exact completeness:** every `f ∈ hypothesisClass p` passes every query with `0` violations
   deterministically (`relabelGroupCheck_sound_for_all_perm`, `groupLawTester_complete`).
3. **Prime-order characterization & local-to-global:** for prime `p`,
   `f ∈ hypothesisClass p ↔ ∀ q, relabelGroupCheck f q`
   (`mem_hypothesisClass_iff_forall_relabelGroupCheck`), yielding `LocalToGlobal` with constant
   `p ^ 3` (`relabelGroupCheck_localToGlobal_prime`).
4. **Hoeffding soundness, `locate`, & `Near` transfer:** `locate_relabelGroup_comm`,
   `locate_relabelGroup_assoc`, `groupLawTester_sound`, `locate_relabelGroup_prime`,
   `locate_relabelGroup_near_prime`, and `relabelGroup_near_risk_transfer`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped Classical ENNReal

namespace OpenTheory.Bridge.Generative.GroupLawTester

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Bridge

/-! ## Breakdown of standard BLR additivity under unknown relabelling -/

/-- Standard BLR additivity `linearityCheck` breaks under unknown token relabellings: for every
`p ≥ 2`, `relabelTarget (Equiv.swap 0 1)` fails `linearityCheck` at `((0, 0), (0, 0))`. -/
theorem blr_linearityCheck_fails_under_relabel {p : ℕ} (hp : 2 ≤ p) :
    ¬ linearityCheck (relabelTarget (Equiv.swap (0 : ZMod p) 1)) (((0, 0), (0, 0))) := by
  unfold linearityCheck relabelTarget
  simp only [Prod.fst_add, Prod.snd_add, add_zero, Equiv.symm_swap, Equiv.swap_apply_left]
  intro heq
  have h0 : Equiv.swap (0 : ZMod p) 1 (1 + 1) = 0 :=
    add_left_cancel (a := Equiv.swap (0 : ZMod p) 1 (1 + 1)) (by simpa [add_zero] using heq)
  have h11 : (1 : ZMod p) + 1 = 1 := by
    have h := congrArg (Equiv.swap (0 : ZMod p) 1) h0
    simpa [Equiv.swap_apply_left] using h
  have h10 : (1 : ZMod p) = 0 :=
    add_left_cancel (a := (1 : ZMod p)) (by simpa [add_zero] using h11)
  have hval := congrArg ZMod.val h10
  have hv1 : ((1 : ℕ) : ZMod p).val = 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_zero] at hval
  simp only [Nat.cast_one] at hv1
  omega

/-! ## Purely `π`-invariant group-law checks and conjugation equivariance -/

section Checks

variable {p : ℕ}

/-- Conjugate an arbitrary binary operation `f : ZMod p × ZMod p → ZMod p` by a permutation `π`. -/
def conjugateOp (π : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
    ZMod p × ZMod p → ZMod p :=
  fun x => π (f (π.symm x.1, π.symm x.2))

theorem conjugateOp_add (π : Equiv.Perm (ZMod p)) :
    conjugateOp π (fun x => x.1 + x.2) = relabelTarget π := rfl

/-- Local commutativity check: `f (a, b) = f (b, a)`. -/
def commCheck (f : ZMod p × ZMod p → ZMod p) (q : ZMod p × ZMod p) : Prop :=
  f (q.1, q.2) = f (q.2, q.1)

/-- Local associativity check: `f (f (a, b), c) = f (a, f (b, c))`. -/
def assocCheck (f : ZMod p × ZMod p → ZMod p) (q : ZMod p × ZMod p × ZMod p) : Prop :=
  f (f (q.1, q.2.1), q.2.2) = f (q.1, f (q.2.1, q.2.2))

/-- Local left-cancellation check (Latin-square injectivity along rows):
`f (a, b) = f (a, c) → b = c`. -/
def leftCancelCheck (f : ZMod p × ZMod p → ZMod p) (q : ZMod p × ZMod p × ZMod p) : Prop :=
  f (q.1, q.2.1) = f (q.1, q.2.2) → q.2.1 = q.2.2

/-- Local right-cancellation check: `f (b, a) = f (c, a) → b = c`. -/
def rightCancelCheck (f : ZMod p × ZMod p → ZMod p) (q : ZMod p × ZMod p × ZMod p) : Prop :=
  f (q.2.1, q.1) = f (q.2.2, q.1) → q.2.1 = q.2.2

/-- Combined `π`-invariant abelian group-law check on triples `(a, b, c)`. -/
def relabelGroupCheck (f : ZMod p × ZMod p → ZMod p) (q : ZMod p × ZMod p × ZMod p) : Prop :=
  commCheck f (q.1, q.2.1) ∧ assocCheck f q ∧ leftCancelCheck f q

theorem commCheck_relabel_invariant (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) (a b : ZMod p) :
    commCheck (conjugateOp π f) (π a, π b) ↔ commCheck f (a, b) := by
  simp [commCheck, conjugateOp]

theorem assocCheck_relabel_invariant (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) (a b c : ZMod p) :
    assocCheck (conjugateOp π f) (π a, π b, π c) ↔ assocCheck f (a, b, c) := by
  simp [assocCheck, conjugateOp]

theorem leftCancelCheck_relabel_invariant (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) (a b c : ZMod p) :
    leftCancelCheck (conjugateOp π f) (π a, π b, π c) ↔ leftCancelCheck f (a, b, c) := by
  simp [leftCancelCheck, conjugateOp]

theorem rightCancelCheck_relabel_invariant (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) (a b c : ZMod p) :
    rightCancelCheck (conjugateOp π f) (π a, π b, π c) ↔ rightCancelCheck f (a, b, c) := by
  simp [rightCancelCheck, conjugateOp]

theorem relabelGroupCheck_relabel_invariant (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) (a b c : ZMod p) :
    relabelGroupCheck (conjugateOp π f) (π a, π b, π c) ↔ relabelGroupCheck f (a, b, c) := by
  unfold relabelGroupCheck
  rw [commCheck_relabel_invariant, assocCheck_relabel_invariant, leftCancelCheck_relabel_invariant]

section UniformInvariance

variable [NeZero p]

/-- Exact `π`-invariance of the uniform commutativity violation rate. -/
theorem rej_commCheck_conjugateOp (π : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) commCheck (conjugateOp π f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) commCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij (fun (q : ZMod p × ZMod p) _ => (π.symm q.1, π.symm q.2)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := commCheck_relabel_invariant π f (π.symm q.1) (π.symm q.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr hq.2
  · intro q₁ _ q₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (π.symm.injective h1) (π.symm.injective h2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(π q.1, π q.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (commCheck_relabel_invariant π f q.1 q.2).mp hq.2

/-- Exact `π`-invariance of the uniform associativity violation rate. -/
theorem rej_assocCheck_conjugateOp (π : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) assocCheck (conjugateOp π f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) assocCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij (fun (q : ZMod p × ZMod p × ZMod p) _ => (π.symm q.1, π.symm q.2.1, π.symm q.2.2)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := assocCheck_relabel_invariant π f (π.symm q.1) (π.symm q.2.1) (π.symm q.2.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr hq.2
  · intro q₁ _ q₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (π.symm.injective h1) (Prod.ext (π.symm.injective h2) (π.symm.injective h3))
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(π q.1, π q.2.1, π q.2.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (assocCheck_relabel_invariant π f q.1 q.2.1 q.2.2).mp hq.2

/-- Exact `π`-invariance of the combined group-law violation rate. -/
theorem rej_relabelGroupCheck_conjugateOp (π : Equiv.Perm (ZMod p))
    (f : ZMod p × ZMod p → ZMod p) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck
        (conjugateOp π f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij (fun (q : ZMod p × ZMod p × ZMod p) _ => (π.symm q.1, π.symm q.2.1, π.symm q.2.2)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := relabelGroupCheck_relabel_invariant π f (π.symm q.1) (π.symm q.2.1) (π.symm q.2.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr hq.2
  · intro q₁ _ q₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (π.symm.injective h1) (Prod.ext (π.symm.injective h2) (π.symm.injective h3))
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(π q.1, π q.2.1, π q.2.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (relabelGroupCheck_relabel_invariant π f q.1 q.2.1 q.2.2).mp hq.2

omit [NeZero p] in
/-- **Exact deterministic completeness for all permutations (`M3-A4`):** every `relabelTarget π`
passes `relabelGroupCheck` on every triple with zero violation rate and is accepted on every
query sequence for any threshold `τ ≥ 0`. -/
theorem relabelGroupCheck_sound_for_all_perm (π : Equiv.Perm (ZMod p)) :
    (∀ q : ZMod p × ZMod p × ZMod p, relabelGroupCheck (relabelTarget π) q) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (relabelTarget π) = 0 ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ (m : ℕ) (qs : Fin m → ZMod p × ZMod p × ZMod p),
      Accepts relabelGroupCheck (relabelTarget π) τ qs) := by
  have hall : ∀ q : ZMod p × ZMod p × ZMod p, relabelGroupCheck (relabelTarget π) q := by
    rintro ⟨a, b, c⟩
    exact ⟨relabelTarget_comm π a b, relabelTarget_assoc π a b c,
      relabelTarget_left_cancel π a b c⟩
  exact ⟨hall, rej_eq_zero_of_forall hall, fun τ hτ _ qs => accepts_of_forall hτ hall qs⟩

theorem relabelGroupCheck_of_mem_hypothesisClass {f : ZMod p × ZMod p → ZMod p}
    (hf : f ∈ hypothesisClass p) :
    ∀ q : ZMod p × ZMod p × ZMod p, relabelGroupCheck f q := by
  obtain ⟨π, rfl⟩ := hf
  exact (relabelGroupCheck_sound_for_all_perm π).1

end UniformInvariance

end Checks

/-! ## Prime-order group classification and `LocalToGlobal` -/

section PrimeClassification

private structure OpCarrier (p : ℕ) [NeZero p] where
  val : ZMod p
deriving DecidableEq

private def opCarrierEquiv (p : ℕ) [NeZero p] : OpCarrier p ≃ ZMod p where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeOpCarrier (p : ℕ) [NeZero p] : Fintype (OpCarrier p) :=
  Fintype.ofEquiv (ZMod p) (opCarrierEquiv p).symm

/-- **Prime-order finite-group classification (`M3-A4`):** for prime `p`, a binary operation
`f : ZMod p × ZMod p → ZMod p` lies in `hypothesisClass p` if and only if it passes
`relabelGroupCheck` on every triple `(a, b, c)`. -/
theorem mem_hypothesisClass_iff_forall_relabelGroupCheck {p : ℕ} [hp : Fact (Nat.Prime p)]
    (f : ZMod p × ZMod p → ZMod p) :
    f ∈ hypothesisClass p ↔ ∀ triple : ZMod p × ZMod p × ZMod p, relabelGroupCheck f triple := by
  constructor
  · exact relabelGroupCheck_of_mem_hypothesisClass
  · intro hall
    have hcomm : ∀ a b : ZMod p, f (a, b) = f (b, a) := fun a b => (hall (a, b, 0)).1
    have hassoc : ∀ a b c : ZMod p, f (f (a, b), c) = f (a, f (b, c)) :=
      fun a b c => (hall (a, b, c)).2.1
    have hlcancel : ∀ a b c : ZMod p, f (a, b) = f (a, c) → b = c :=
      fun a b c => (hall (a, b, c)).2.2
    have hsurj : ∀ a : ZMod p, Function.Surjective (fun b => f (a, b)) := fun a =>
      (Finite.injective_iff_surjective).mp (fun b c h => hlcancel a b c h)
    -- Construct the two-sided identity `e` and inverses `invFun`.
    obtain ⟨e, he0⟩ := hsurj 0 0
    dsimp only at he0
    have he_left : ∀ x : ZMod p, f (e, x) = x := by
      intro x
      apply hlcancel 0
      rw [← hassoc 0 e x, he0]
    have he_right : ∀ x : ZMod p, f (x, e) = x := fun x => (hcomm x e).trans (he_left x)
    let invFun : ZMod p → ZMod p := fun x => (hsurj x e).choose
    have hinv_right : ∀ x : ZMod p, f (x, invFun x) = e := fun x => (hsurj x e).choose_spec
    have hinv_left : ∀ x : ZMod p, f (invFun x, x) = e :=
      fun x => (hcomm (invFun x) x).trans (hinv_right x)
    -- Equip `OpCarrier p` with the genuine `Group` structure induced by `f`.
    let grp : Group (OpCarrier p) :=
      { mul := fun x y => ⟨f (x.val, y.val)⟩
        mul_assoc := fun x y z => by
          change OpCarrier.mk (f (f (x.val, y.val), z.val)) =
            OpCarrier.mk (f (x.val, f (y.val, z.val)))
          rw [hassoc]
        one := ⟨e⟩
        one_mul := fun x => by
          change OpCarrier.mk (f (e, x.val)) = x
          rw [he_left]
        mul_one := fun x => by
          change OpCarrier.mk (f (x.val, e)) = x
          rw [he_right]
        inv := fun x => ⟨invFun x.val⟩
        inv_mul_cancel := fun x => by
          change OpCarrier.mk (f (invFun x.val, x.val)) = ⟨e⟩
          rw [hinv_left] }
    have hcard_carrier : Fintype.card (OpCarrier p) = p := by
      rw [Fintype.card_congr (opCarrierEquiv p), ZMod.card]
    -- Since `p` is prime (`p ≥ 2`), pick a non-identity element `g ≠ 1`.
    have hp2 : 2 ≤ p := hp.out.two_le
    have hex_ne : ∃ g : OpCarrier p, g ≠ @One.one _ grp.toOne := by
      by_contra h
      push Not at h
      have hcard1 : Fintype.card (OpCarrier p) ≤ 1 := by
        have hsub : (Finset.univ : Finset (OpCarrier p)) ⊆ {@One.one _ grp.toOne} := by
          intro x _
          simp [h x]
        calc Fintype.card (OpCarrier p) = (Finset.univ : Finset (OpCarrier p)).card := rfl
          _ ≤ ({@One.one _ grp.toOne} : Finset (OpCarrier p)).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
      omega
    obtain ⟨g, hg_ne⟩ := hex_ne
    let : Group (OpCarrier p) := grp
    have hdvd : orderOf g ∣ p := by
      have h1 : orderOf g ∣ Fintype.card (OpCarrier p) := orderOf_dvd_card
      rwa [hcard_carrier] at h1
    have hord_ne1 : orderOf g ≠ 1 := by
      intro h1
      exact hg_ne (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf g = p :=
      (hp.out.eq_one_or_self_of_dvd (orderOf g) hdvd).resolve_left hord_ne1
    -- Define the bijection `π : ZMod p ≃ ZMod p` by `k ↦ (g ^ k.val).val`.
    let toFun : ZMod p → ZMod p := fun k => (g ^ k.val).val
    have hinj : Function.Injective toFun := by
      intro x y hxy
      have hpow : g ^ x.val = g ^ y.val := by
        cases hx : g ^ x.val
        cases hy : g ^ y.val
        have hv : (g ^ x.val).val = (g ^ y.val).val := hxy
        rw [hx, hy] at hv
        congr
      have hxlt : x.val < orderOf g := hord_eq.symm ▸ x.val_lt
      have hylt : y.val < orderOf g := hord_eq.symm ▸ y.val_lt
      have hval_eq : x.val = y.val :=
        (pow_injOn_Iio_orderOf (x := g) (Set.mem_Iio.mpr hxlt) (Set.mem_Iio.mpr hylt) hpow)
      exact (ZMod.val_injective p) hval_eq
    let π : Equiv.Perm (ZMod p) := Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp hinj)
    have hπ_add : ∀ x y : ZMod p, π (x + y) = f (π x, π y) := by
      intro x y
      change (g ^ (x + y).val).val = f ((g ^ x.val).val, (g ^ y.val).val)
      have hval_add : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
      have hpow_mod : g ^ ((x.val + y.val) % p) = g ^ (x.val + y.val) := by
        have h1 := pow_mod_orderOf g (x.val + y.val)
        rwa [hord_eq] at h1
      rw [hval_add, hpow_mod, pow_add]
      rfl
    refine ⟨π, funext fun q => ?_⟩
    rcases q with ⟨a, b⟩
    unfold relabelTarget
    rw [hπ_add (π.symm a) (π.symm b), π.apply_symm_apply, π.apply_symm_apply]

/-- **Local-to-global inequality for prime-order relabelled modular addition (`M3-A4`):**
for prime `p`, `relabelGroupCheck` satisfies `LocalToGlobal` for `hypothesisClass p` with
constant `p ^ 3`. -/
theorem relabelGroupCheck_localToGlobal_prime {p : ℕ} [hp : Fact (Nat.Prime p)] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (hypothesisClass p) ((p ^ 3 : ℕ) : ℝ≥0∞) := by
  intro f
  by_cases hf : f ∈ hypothesisClass p
  · rw [distToSet_of_mem hf]
    exact zero_le
  · have hnotall : ¬ ∀ q : ZMod p × ZMod p × ZMod p, relabelGroupCheck f q := by
      intro hall
      exact hf ((mem_hypothesisClass_iff_forall_relabelGroupCheck f).mpr hall)
    push Not at hnotall
    obtain ⟨q₀, hq₀⟩ := hnotall
    have hcard_pos : 1 ≤ (Finset.univ.filter (fun q : ZMod p × ZMod p × ZMod p =>
        ¬ relabelGroupCheck f q)).card :=
      Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
    have hcard_univ : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
      ring
    have hp3_pos : (0 : ℝ) < ((p ^ 3 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos hp.out.pos 3)
    have hrej_ge : (1 : ℝ≥0∞) ≤ ((p ^ 3 : ℕ) : ℝ≥0∞) *
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck f := by
      rw [rej_uniformOn, hcard_univ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hge1 : (1 : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) *
          (((Finset.univ.filter (fun q : ZMod p × ZMod p × ZMod p =>
              ¬ relabelGroupCheck f q)).card : ℝ) / ((p ^ 3 : ℕ) : ℝ)) := by
        rw [mul_div_cancel₀ _ hp3_pos.ne']
        exact_mod_cast hcard_pos
      simpa using ENNReal.ofReal_le_ofReal hge1
    have hdist_le1 : distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (hypothesisClass p) ≤ 1 := by
      refine (distToSet_le (g := relabelTarget 1)
        (show relabelTarget (p := p) 1 ∈ hypothesisClass p from ⟨1, rfl⟩)).trans ?_
      exact taskDist_le_one f (relabelTarget 1)
    exact hdist_le1.trans hrej_ge

end PrimeClassification

/-! ## Hoeffding soundness, completeness, `locate` & `Near` transfer (`M3-A4`) -/

section HoeffdingBridge

variable {p : ℕ} [NeZero p]

/-- **Hoeffding soundness for commutativity testing (`M3-A4`):** the probability over `m` IID
uniform pair queries that `commCheck` accepts at threshold `τ` while the true commutativity
violation rate exceeds `τ + t` is at most `exp (-2 * m * t²)`. -/
theorem locate_relabelGroup_comm (f : ZMod p × ZMod p → ZMod p) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) m
        {qs | Accepts commCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) commCheck f} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  by_cases hfar : ENNReal.ofReal (τ + t) <
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) commCheck f
  · simp only [hfar, and_true]
    refine accept_le (Set.toFinite _).measurableSet ht ?_ m
    by_cases hτt : τ + t ≤ 0
    · exact hτt.trans ENNReal.toReal_nonneg
    · exact ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).mp hfar).le
  · simp [hfar]

/-- **Hoeffding soundness for associativity testing (`M3-A4`):** the probability over `m` IID
uniform triple queries that `assocCheck` accepts at threshold `τ` while the true associativity
violation rate exceeds `τ + t` is at most `exp (-2 * m * t²)`. -/
theorem locate_relabelGroup_assoc (f : ZMod p × ZMod p → ZMod p) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts assocCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) assocCheck f} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  by_cases hfar : ENNReal.ofReal (τ + t) <
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) assocCheck f
  · simp only [hfar, and_true]
    refine accept_le (Set.toFinite _).measurableSet ht ?_ m
    by_cases hτt : τ + t ≤ 0
    · exact hτt.trans ENNReal.toReal_nonneg
    · exact ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).mp hfar).le
  · simp [hfar]

/-- **Hoeffding soundness for the combined `π`-invariant group-law tester (`M3-A4`):** if the
true group-law violation rate is at least `τ + t` (`t ≥ 0`), acceptance probability on `m` IID
uniform triple queries is at most `exp (-2 * m * t²)`. -/
theorem groupLawTester_sound (f : ZMod p × ZMod p → ZMod p) {τ t : ℝ} (ht : 0 ≤ t)
    (hrej : τ + t ≤
      (rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck f).toReal)
    (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts relabelGroupCheck f τ qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  accept_le (Set.toFinite _).measurableSet ht hrej m

/-- **Perfect completeness of the `π`-invariant group-law tester (`M3-A4`):** every target in
`hypothesisClass p` is rejected with probability `0` for any threshold `τ ≥ 0`. -/
theorem groupLawTester_complete {f : ZMod p × ZMod p → ZMod p} (hf : f ∈ hypothesisClass p)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | ¬ Accepts relabelGroupCheck f τ qs} = 0 := by
  obtain ⟨π, rfl⟩ := hf
  exact reject_eq_zero (relabelGroupCheck_sound_for_all_perm π).2.1 hτ m

/-- **Bridge `locate` theorem for prime-order relabelled modular addition (`M3-A4`):**
the probability over `m` IID uniform triple queries that the `π`-invariant group-law tester
accepts while `f` is farther than `p³ * (τ + t)` from `hypothesisClass p` is at most
`exp (-2 * m * t²)`. -/
theorem locate_relabelGroup_prime {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p × ZMod p → ZMod p)
    {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts relabelGroupCheck f τ qs ∧
          ((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (hypothesisClass p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    relabelGroupCheck_localToGlobal_prime (f := f) (Set.toFinite _).measurableSet ht m

/-- **Setting-level `Near` localization for prime-order relabelled modular addition (`M3-A4`):**
outside an event of probability at most `exp (-2 * m * t²)`, acceptance places every uniform
noiseless setting with target `f` in `Near (p³ * (τ + t)) (hypothesisClass p)`. -/
theorem locate_relabelGroup_near_prime {p : ℕ} [Fact (Nat.Prime p)]
    {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    (f : ZMod p × ZMod p → ZMod p) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts relabelGroupCheck f τ qs ∧
          ∃ s : Setting (ZMod p × ZMod p) (ZMod p) O Θ U n,
            Population.Uniform s.population ∧ Task.Deterministic s.task f ∧
            s ∉ Near (((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t)) (hypothesisClass p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_near (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    relabelGroupCheck_localToGlobal_prime (f := f) (Set.toFinite _).measurableSet ht m

/-- **Fixed-parameter `Near` risk transfer for relabelled modular addition (`M3-A4`):**
connects `Near ε (hypothesisClass p)` directly to `Bridge.Transfer.risk_le_of_near`. -/
theorem relabelGroup_near_risk_transfer {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    {s : Setting (ZMod p × ZMod p) (ZMod p) O Θ U n}
    (hs : s ∈ Near ε (hypothesisClass p))
    (hreg : s ∈ RiskRegular B θ)
    (h : s ∈ RetaskBound (hypothesisClass p) θ b) :
    s.risk θ ≤ b + B * ε.toReal :=
  risk_le_of_near (fun _ _ => measurable_of_countable _) hB0 hε hs hreg h

end HoeffdingBridge

/-! ## Dimension-free (`O(1)`) `LocalToGlobal` for commutativity & `π`-invariance summary -/

section SharpCommutativity

/-- The set of all commutative binary operations on `ZMod p`. -/
def symmetricClass (p : ℕ) : Set (ZMod p × ZMod p → ZMod p) :=
  {g | ∀ a b : ZMod p, g (a, b) = g (b, a)}

theorem hypothesisClass_subset_symmetricClass {p : ℕ} [NeZero p] :
    hypothesisClass p ⊆ symmetricClass p := by
  rintro f ⟨π, rfl⟩ a b
  exact relabelTarget_comm π a b

/-- **Tight dimension-free `LocalToGlobal` for `commCheck` (constant `1/2`, independent of `p`):**
for any binary operation `f : ZMod p × ZMod p → ZMod p`, symmetrizing along the upper triangle
`a.val ≤ b.val` modifies at most one entry from every disagreeing unordered pair `{a, b}`,
yielding `distToSet (uniformOn Set.univ) f (symmetricClass p) ≤ (1 / 2) * rej ... commCheck f`. -/
theorem commCheck_localToGlobal_half {p : ℕ} [NeZero p] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      commCheck (symmetricClass p) (ENNReal.ofReal (1 / 2)) := by
  classical
  refine localToGlobal_of_counting (c := (1 / 2 : ℝ)) (by norm_num) fun f => ?_
  let g : ZMod p × ZMod p → ZMod p :=
    fun x => if x.1.val ≤ x.2.val then f (x.1, x.2) else f (x.2, x.1)
  have hg : g ∈ symmetricClass p := by
    intro a b
    dsimp only [g]
    by_cases hab : a.val ≤ b.val
    · by_cases hba : b.val ≤ a.val
      · have heq : a = b := ZMod.val_injective p (le_antisymm hab hba)
        subst heq
        simp
      · simp [hab, hba]
    · have hba : b.val ≤ a.val := le_of_not_ge hab
      simp [hab, hba]
  refine ⟨g, hg, ?_⟩
  let D : Finset (ZMod p × ZMod p) := Finset.univ.filter fun x => f x ≠ g x
  let Dswap : Finset (ZMod p × ZMod p) := D.image Prod.swap
  let V : Finset (ZMod p × ZMod p) := Finset.univ.filter fun q => ¬ commCheck f q
  have hD_lt : ∀ x ∈ D, x.2.val < x.1.val := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hle
    have h1 : x.1.val ≤ x.2.val := not_lt.mp hle
    exact hx.2 (by simp [g, h1])
  have hD_sub : D ⊆ V := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt : x.2.val < x.1.val := hD_lt x (Finset.mem_filter.mpr hx)
    have hnotle : ¬ (x.1.val ≤ x.2.val) := not_le.mpr hlt
    intro hcomm
    apply hx.2
    simpa [g, hnotle, commCheck] using hcomm
  have hDswap_sub : Dswap ⊆ V := by
    intro y hy
    obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hy
    have hxV : x ∈ V := hD_sub hxD
    rw [Finset.mem_filter] at hxV ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hcomm
    exact hxV.2 hcomm.symm
  have hdisj : Disjoint D Dswap := by
    rw [Finset.disjoint_left]
    intro x hxD hxS
    obtain ⟨y, hyD, hyx⟩ := Finset.mem_image.mp hxS
    have h1 : x.2.val < x.1.val := hD_lt x hxD
    have h2 : y.2.val < y.1.val := hD_lt y hyD
    have h1' : y.1.val < y.2.val := by simpa [← hyx] using h1
    omega
  have hcard_swap : Dswap.card = D.card :=
    Finset.card_image_of_injective D Prod.swap_injective
  have h2card : 2 * D.card ≤ V.card := by
    calc 2 * D.card = D.card + Dswap.card := by rw [hcard_swap]; ring
      _ = (D ∪ Dswap).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ V.card := Finset.card_le_card (Finset.union_subset hD_sub hDswap_sub)
  have h2cardR : (2 : ℝ) * (D.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast h2card
  have hcardN : (0 : ℝ) ≤ (Fintype.card (ZMod p × ZMod p) : ℝ) := Nat.cast_nonneg _
  have hdiv : (D.card : ℝ) / (Fintype.card (ZMod p × ZMod p) : ℝ) ≤
      (1 / 2 : ℝ) * ((V.card : ℝ) / (Fintype.card (ZMod p × ZMod p) : ℝ)) := by
    have h1 : (D.card : ℝ) ≤ (1 / 2 : ℝ) * (V.card : ℝ) := by linarith
    calc (D.card : ℝ) / (Fintype.card (ZMod p × ZMod p) : ℝ)
        ≤ ((1 / 2 : ℝ) * (V.card : ℝ)) / (Fintype.card (ZMod p × ZMod p) : ℝ) :=
          div_le_div_of_nonneg_right h1 hcardN
      _ = (1 / 2 : ℝ) * ((V.card : ℝ) / (Fintype.card (ZMod p × ZMod p) : ℝ)) := by ring
  simpa [D, V] using hdiv

/-- **Constant-factor (`c = 1`, independent of `p`) `LocalToGlobal` for `commCheck`:**
immediate tightening over the `p³` full-group-law constant on the commutativity projection. -/
theorem commCheck_localToGlobal_const {p : ℕ} [NeZero p] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      commCheck (symmetricClass p) 1 := by
  refine commCheck_localToGlobal_half.mono_const ?_
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 := ENNReal.ofReal_one

/-- **Sharp dimension-free Hoeffding localization for `commCheck`:** acceptance at threshold `τ`
while `f` is farther than `(1/2) * (τ + t)` from `symmetricClass p` has probability at most
`exp (-2 m t²)`, completely independent of `p`. -/
theorem locate_comm_sharp {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p)
    {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) m
        {qs | Accepts commCheck f τ qs ∧
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (symmetricClass p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p))) (τ := τ)
    commCheck_localToGlobal_half (f := f) (Set.toFinite _).measurableSet ht m

/-- **Dimension-free `O(1/ε² log(1/δ))` query complexity for commutativity testing:** with
`m ≥ log (1 / δ) / (8 ε²)` uniform pair queries (independent of `p`), zero-threshold `commCheck`
localizes `f` within `ε` of `symmetricClass p` with failure probability at most `δ`. -/
theorem locate_comm_sharp_query_complexity {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {m : ℕ}
    (hm : Real.log (1 / δ) / (8 * ε ^ 2) ≤ (m : ℝ)) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) m
        {qs | Accepts commCheck f 0 qs ∧
          ENNReal.ofReal ε <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (symmetricClass p)} ≤
      ENNReal.ofReal δ := by
  have hmul : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (0 + 2 * ε) = ENNReal.ofReal ε := by
    rw [zero_add, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hloc := locate_comm_sharp f (τ := 0) (t := 2 * ε) (by linarith) m
  rw [hmul] at hloc
  refine hloc.trans (ENNReal.ofReal_le_ofReal ?_)
  have h8 : (0 : ℝ) < 8 * ε ^ 2 := by positivity
  have hmul_le : Real.log (1 / δ) ≤ (m : ℝ) * (8 * ε ^ 2) := (div_le_iff₀ h8).mp hm
  have hlog : -2 * (m : ℝ) * (2 * ε) ^ 2 ≤ Real.log δ := by
    have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    linarith
  calc Real.exp (-2 * (m : ℝ) * (2 * ε) ^ 2)
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hlog
    _ = δ := Real.exp_log hδ

/-- **Consolidated `π`-invariance summary for `GroupLawTester`:** every component local check
(`commCheck`, `assocCheck`, `leftCancelCheck`, `relabelGroupCheck`) and the uniform combined
rejection rate are strictly invariant under conjugation by any `π ∈ Equiv.Perm (ZMod p)`. -/
theorem groupLawTester_relabel_invariant_summary {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
    (∀ a b : ZMod p, commCheck (conjugateOp π f) (π a, π b) ↔ commCheck f (a, b)) ∧
    (∀ a b c : ZMod p, assocCheck (conjugateOp π f) (π a, π b, π c) ↔ assocCheck f (a, b, c)) ∧
    (∀ a b c : ZMod p,
      leftCancelCheck (conjugateOp π f) (π a, π b, π c) ↔ leftCancelCheck f (a, b, c)) ∧
    (∀ a b c : ZMod p,
      relabelGroupCheck (conjugateOp π f) (π a, π b, π c) ↔ relabelGroupCheck f (a, b, c)) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck
        (conjugateOp π f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck f :=
  ⟨commCheck_relabel_invariant π f, assocCheck_relabel_invariant π f,
    leftCancelCheck_relabel_invariant π f, relabelGroupCheck_relabel_invariant π f,
    rej_relabelGroupCheck_conjugateOp π f⟩

end SharpCommutativity

end OpenTheory.Bridge.Generative.GroupLawTester
