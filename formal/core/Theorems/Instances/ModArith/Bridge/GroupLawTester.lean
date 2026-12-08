import Assumptions.Instances.ModArith
import Theorems.Bridge.Basic
import Theorems.Bridge.Tester
import Theorems.Bridge.Transfer
import Theorems.Bridge.EndToEndChain
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Problems.BridgeContract
import Problems.Dominance
import Mathlib.GroupTheory.OrderOfElement

/-! # `π`-Invariant Group-Law Bridge Tester (`Theorems/Instances/ModArith/Bridge/GroupLawTester.lean`)

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLawTester`) upgrades legacy
`Bridge/Instances/ModArith/GroupLawTester.lean` directly onto the Stage 2/3 spine
(`Assumptions.Instances.ModArith`, `Objects.Setup`, `Objects.Derived.realRisk`,
`Assumptions.Lattice.NearDetTask`, `Problems.LocalToGlobalCert`, `Problems.BlackBoxTesterCert`,
`Problems.NearTransferContract`, `Problems.tester_compose_nearTransfer`, `Problems.TheoremFamily`,
and kernel-checked `Problems.Dominates`):

1. **Breakdown of BLR additivity under unknown relabelling (`blr_linearityCheck_fails_under_relabel`)**:
   for every `p ≥ 2`, `relabelTarget (Equiv.swap 0 1)` fails `linearityCheck` at `((0, 0), (0, 0))`.
2. **Exact `π`-invariant group-law checks (`commCheck`, `assocCheck`, `leftCancelCheck`,
   `rightCancelCheck`, `relabelGroupCheck`)**: point-by-point conjugation equivariance and exact
   invariance of uniform violation rates (`rej_relabelGroupCheck_conjugateOp`).
3. **Prime-order finite-group classification & `LocalToGlobal`**:
   for prime `p`, `f ∈ relabelHypothesisClass p ↔ ∀ triple, relabelGroupCheck f triple`
   (`mem_relabelHypothesisClass_iff_forall_relabelGroupCheck`), yielding counting `LocalToGlobal`
   with constant `p ^ 3` (`relabelGroupCheck_localToGlobal_prime`).
4. **Sharp dimension-free (`c = 1 / 2`) commutativity tester**:
   `commCheck_localToGlobal_half` (`O(1 / ε² log (1 / δ))` query complexity,
   `locate_comm_sharp_query_complexity`), strictly tightening `commCheck_localToGlobal_const`
   (`c = 1`), proved via kernel-checked `Problems.Dominates` (`commCheck_half_dominates_const`).
5. **Typed Bridge Certificates & End-to-End Composition**:
   - `relabelGroupLocalToGlobalCert`, `relabelGroupTesterCert`, `relabelGroupSetupTesterCert`,
     `relabelGroup_isBlackBoxTestable`;
   - `commCheckLocalToGlobalCert`, `commCheckTesterCert`, `commCheck_isBlackBoxTestable`;
   - `relabelGroup_nearTransferContract` (`TransferChannel.fixedParam`) and
     `relabelGroup_tester_compose_transfer` via `Problems.tester_compose_nearTransfer`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.EndToEndChain
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLawTester

/-! ## 1. Breakdown of Standard BLR Additivity Under Unknown Relabelling -/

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

/-! ## 2. Purely `π`-Invariant Group-Law Checks and Conjugation Equivariance -/

section Checks

variable {p : ℕ}

/-- Left cancellation for every relabelled modular addition operation `relabelTarget π`. -/
theorem relabelTarget_left_cancel (π : Equiv.Perm (ZMod p)) (a b c : ZMod p)
    (h : relabelTarget π (a, b) = relabelTarget π (a, c)) : b = c :=
  π.symm.injective (add_left_cancel (π.injective h))

/-- Conjugate an arbitrary binary operation `f : ZMod p × ZMod p → ZMod p` by a permutation `π`. -/
def conjugateOp (π : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
    ZMod p × ZMod p → ZMod p :=
  fun x => π (f (π.symm x.1, π.symm x.2))

theorem conjugateOp_add (π : Equiv.Perm (ZMod p)) :
    conjugateOp π (fun x => x.1 + x.2) = relabelTarget π := rfl

/-- Local commutativity check: `f (a, b) = f (b, a)`. -/
def commCheck (f : ZMod p × ZMod p → ZMod p) (pair : ZMod p × ZMod p) : Prop :=
  f (pair.1, pair.2) = f (pair.2, pair.1)

/-- Local associativity check: `f (f (a, b), c) = f (a, f (b, c))`. -/
def assocCheck (f : ZMod p × ZMod p → ZMod p) (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  f (f (triple.1, triple.2.1), triple.2.2) = f (triple.1, f (triple.2.1, triple.2.2))

/-- Local left-cancellation check (Latin-square injectivity along rows):
`f (a, b) = f (a, c) → b = c`. -/
def leftCancelCheck (f : ZMod p × ZMod p → ZMod p) (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  f (triple.1, triple.2.1) = f (triple.1, triple.2.2) → triple.2.1 = triple.2.2

/-- Local right-cancellation check: `f (b, a) = f (c, a) → b = c`. -/
def rightCancelCheck (f : ZMod p × ZMod p → ZMod p) (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  f (triple.2.1, triple.1) = f (triple.2.2, triple.1) → triple.2.1 = triple.2.2

/-- Combined `π`-invariant abelian group-law check on triples `(a, b, c)`. -/
def relabelGroupCheck (f : ZMod p × ZMod p → ZMod p)
    (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  commCheck f (triple.1, triple.2.1) ∧ assocCheck f triple ∧ leftCancelCheck f triple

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
  refine Finset.card_bij (fun (pair : ZMod p × ZMod p) _ => (π.symm pair.1, π.symm pair.2))
    ?_ ?_ ?_
  · intro pair hpair
    rw [Finset.mem_filter] at hpair ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := commCheck_relabel_invariant π f (π.symm pair.1) (π.symm pair.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr hpair.2
  · intro x₁ _ x₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (π.symm.injective h1) (π.symm.injective h2)
  · intro pair hpair
    rw [Finset.mem_filter] at hpair
    refine ⟨(π pair.1, π pair.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (commCheck_relabel_invariant π f pair.1 pair.2).mp hpair.2

/-- Exact `π`-invariance of the uniform associativity violation rate. -/
theorem rej_assocCheck_conjugateOp (π : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod p) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) assocCheck (conjugateOp π f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) assocCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij
    (fun (t : ZMod p × ZMod p × ZMod p) _ => (π.symm t.1, π.symm t.2.1, π.symm t.2.2)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := assocCheck_relabel_invariant π f (π.symm t.1) (π.symm t.2.1) (π.symm t.2.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr ht.2
  · intro t₁ _ t₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (π.symm.injective h1) (Prod.ext (π.symm.injective h2) (π.symm.injective h3))
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨(π t.1, π t.2.1, π t.2.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (assocCheck_relabel_invariant π f t.1 t.2.1 t.2.2).mp ht.2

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
  refine Finset.card_bij
    (fun (t : ZMod p × ZMod p × ZMod p) _ => (π.symm t.1, π.symm t.2.1, π.symm t.2.2)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := relabelGroupCheck_relabel_invariant π f (π.symm t.1) (π.symm t.2.1) (π.symm t.2.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr ht.2
  · intro t₁ _ t₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (π.symm.injective h1) (Prod.ext (π.symm.injective h2) (π.symm.injective h3))
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨(π t.1, π t.2.1, π t.2.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (relabelGroupCheck_relabel_invariant π f t.1 t.2.1 t.2.2).mp ht.2

omit [NeZero p] in
/-- **Exact deterministic completeness for all permutations**: every `relabelTarget π` passes
`relabelGroupCheck` on every triple with zero violation rate and is accepted on every query
sequence for any threshold `τ ≥ 0`. -/
theorem relabelGroupCheck_sound_for_all_perm (π : Equiv.Perm (ZMod p)) :
    (∀ triple : ZMod p × ZMod p × ZMod p, relabelGroupCheck (relabelTarget π) triple) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (relabelTarget π) = 0 ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ (m : ℕ) (qs : Fin m → ZMod p × ZMod p × ZMod p),
      Accepts relabelGroupCheck (relabelTarget π) τ qs) := by
  have hall : ∀ triple : ZMod p × ZMod p × ZMod p,
      relabelGroupCheck (relabelTarget π) triple := by
    rintro ⟨a, b, c⟩
    exact ⟨relabelTarget_comm π a b, relabelTarget_assoc π a b c,
      relabelTarget_left_cancel π a b c⟩
  exact ⟨hall, rej_eq_zero_of_forall hall, fun τ hτ _ qs => accepts_of_forall hτ hall qs⟩

theorem relabelGroupCheck_of_mem_relabelHypothesisClass {f : ZMod p × ZMod p → ZMod p}
    (hf : f ∈ relabelHypothesisClass p) :
    ∀ triple : ZMod p × ZMod p × ZMod p, relabelGroupCheck f triple := by
  obtain ⟨π, rfl⟩ := hf
  exact (relabelGroupCheck_sound_for_all_perm π).1

end UniformInvariance

end Checks

/-! ## 3. Prime-Order Group Classification and `LocalToGlobal` -/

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

/-- **Prime-order finite-group classification**: for prime `p`, a binary operation
`f : ZMod p × ZMod p → ZMod p` lies in `relabelHypothesisClass p` if and only if it passes
`relabelGroupCheck` on every triple `(a, b, c)`. -/
theorem mem_relabelHypothesisClass_iff_forall_relabelGroupCheck
    {p : ℕ} [hp : Fact (Nat.Prime p)] (f : ZMod p × ZMod p → ZMod p) :
    f ∈ relabelHypothesisClass p ↔
      ∀ triple : ZMod p × ZMod p × ZMod p, relabelGroupCheck f triple := by
  constructor
  · exact relabelGroupCheck_of_mem_relabelHypothesisClass
  · intro hall
    have hcomm : ∀ a b : ZMod p, f (a, b) = f (b, a) := fun a b => (hall (a, b, 0)).1
    have hassoc : ∀ a b c : ZMod p, f (f (a, b), c) = f (a, f (b, c)) :=
      fun a b c => (hall (a, b, c)).2.1
    have hlcancel : ∀ a b c : ZMod p, f (a, b) = f (a, c) → b = c :=
      fun a b c => (hall (a, b, c)).2.2
    have hsurj : ∀ a : ZMod p, Function.Surjective (fun b => f (a, b)) := fun a =>
      (Finite.injective_iff_surjective).mp (fun b c h => hlcancel a b c h)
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
    refine ⟨π, funext fun pair => ?_⟩
    rcases pair with ⟨a, b⟩
    unfold relabelTarget
    rw [hπ_add (π.symm a) (π.symm b), π.apply_symm_apply, π.apply_symm_apply]

/-- **Local-to-global inequality for prime-order relabelled modular addition**: for prime `p`,
`relabelGroupCheck` satisfies `LocalToGlobal` for `relabelHypothesisClass p` with constant `p ^ 3`. -/
theorem relabelGroupCheck_localToGlobal_prime {p : ℕ} [hp : Fact (Nat.Prime p)] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      relabelGroupCheck (relabelHypothesisClass p) ((p ^ 3 : ℕ) : ℝ≥0∞) := by
  intro f
  by_cases hf : f ∈ relabelHypothesisClass p
  · rw [distToSet_of_mem hf]
    exact zero_le
  · have hnotall : ¬ ∀ triple : ZMod p × ZMod p × ZMod p, relabelGroupCheck f triple := by
      intro hall
      exact hf ((mem_relabelHypothesisClass_iff_forall_relabelGroupCheck f).mpr hall)
    push Not at hnotall
    obtain ⟨t₀, ht₀⟩ := hnotall
    have hcard_pos : 1 ≤ (Finset.univ.filter (fun triple : ZMod p × ZMod p × ZMod p =>
        ¬ relabelGroupCheck f triple)).card :=
      Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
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
          (((Finset.univ.filter (fun triple : ZMod p × ZMod p × ZMod p =>
              ¬ relabelGroupCheck f triple)).card : ℝ) / ((p ^ 3 : ℕ) : ℝ)) := by
        rw [mul_div_cancel₀ _ hp3_pos.ne']
        exact_mod_cast hcard_pos
      simpa using ENNReal.ofReal_le_ofReal hge1
    have hdist_le1 : distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (relabelHypothesisClass p) ≤ 1 := by
      refine (distToSet_le (g := relabelTarget 1)
        (show relabelTarget (p := p) 1 ∈ relabelHypothesisClass p from ⟨1, rfl⟩)).trans ?_
      exact taskDist_le_one f (relabelTarget 1)
    exact hdist_le1.trans hrej_ge

end PrimeClassification

/-! ## 4. Hoeffding Soundness, Completeness, `locate`, `NearDetTask` Transfer & Certificates -/

section HoeffdingBridge

variable {p : ℕ} [NeZero p]

/-- **Hoeffding soundness for commutativity testing**: the probability over `m` IID uniform pair
queries that `commCheck` accepts at threshold `τ` while the true commutativity violation rate
exceeds `τ + t` is at most `exp (-2 * m * t²)`. -/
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

/-- **Hoeffding soundness for associativity testing**: the probability over `m` IID uniform triple
queries that `assocCheck` accepts at threshold `τ` while the true associativity violation rate
exceeds `τ + t` is at most `exp (-2 * m * t²)`. -/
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

/-- **Hoeffding soundness for the combined `π`-invariant group-law tester**: if the true
group-law violation rate is at least `τ + t` (`t ≥ 0`), acceptance probability on `m` IID uniform
triple queries is at most `exp (-2 * m * t²)`. -/
theorem groupLawTester_sound (f : ZMod p × ZMod p → ZMod p) {τ t : ℝ} (ht : 0 ≤ t)
    (hrej : τ + t ≤
      (rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) relabelGroupCheck f).toReal)
    (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts relabelGroupCheck f τ qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  accept_le (Set.toFinite _).measurableSet ht hrej m

/-- **Perfect completeness of the `π`-invariant group-law tester**: every target in
`relabelHypothesisClass p` is rejected with probability `0` for any threshold `τ ≥ 0`. -/
theorem groupLawTester_complete {f : ZMod p × ZMod p → ZMod p} (hf : f ∈ relabelHypothesisClass p)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | ¬ Accepts relabelGroupCheck f τ qs} = 0 := by
  obtain ⟨π, rfl⟩ := hf
  exact reject_eq_zero (relabelGroupCheck_sound_for_all_perm π).2.1 hτ m

/-- **Bridge `locate` theorem for prime-order relabelled modular addition**: the probability over
`m` IID uniform triple queries that `relabelGroupCheck` accepts while `f` is farther than
`p³ * (τ + t)` from `relabelHypothesisClass p` is at most `exp (-2 * m * t²)`. -/
theorem locate_relabelGroup_prime {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p × ZMod p → ZMod p)
    {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts relabelGroupCheck f τ qs ∧
          ((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              (relabelHypothesisClass p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    relabelGroupCheck_localToGlobal_prime (f := f) (Set.toFinite _).measurableSet ht m

/-- **Setup-level `NearDetTask` localization for prime-order relabelled modular addition**:
outside an event of probability at most `exp (-2 * m * t²)`, acceptance places every uniform
noiseless `Objects.Setup` with target `f` in `NearDetTask (p³ * (τ + t)) (relabelHypothesisClass p)`. -/
theorem locate_relabelGroup_near_prime {p : ℕ} [Fact (Nat.Prime p)]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (f : ZMod p × ZMod p → ZMod p) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts relabelGroupCheck f τ qs ∧
          ∃ s : Setup (ZMod p × ZMod p) (ZMod p) O Θ U T D,
            Population.Uniform s.world.population ∧ Task.Deterministic s.world.task f ∧
            s ∉ (NearDetTask (((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t))
              (relabelHypothesisClass p) : Region (ZMod p × ZMod p) (ZMod p) O Θ U T D)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_near (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    relabelGroupCheck_localToGlobal_prime (f := f) (Set.toFinite _).measurableSet ht m

/-- **Fixed-parameter `NearDetTask` risk transfer for relabelled modular addition** grounded onto
`Objects.Setup`, `Objects.Derived.realRisk`, and `Theorems.Bridge.realRisk_le_of_nearDetTask`. -/
theorem relabelGroup_near_risk_transfer {O Θ U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    {s : Setup (ZMod p × ZMod p) (ZMod p) O Θ U T D}
    (hs : s ∈ (NearDetTask ε (relabelHypothesisClass p) :
      Region (ZMod p × ZMod p) (ZMod p) O Θ U T D))
    (hreg : s ∈ DetRiskRegular B θ)
    (h : s ∈ DetRetaskBound (relabelHypothesisClass p) θ b) :
    realRisk s θ ≤ b + B * ε.toReal :=
  realRisk_le_of_nearDetTask (fun _ _ => measurable_of_countable _) hB0 hε hs hreg h

/-- **`Problems.LocalToGlobalCert`** for prime-order relabelled modular addition. -/
def relabelGroupLocalToGlobalCert (p : ℕ) [Fact (Nat.Prime p)] :
    LocalToGlobalCert (ZMod p × ZMod p → ZMod p) (relabelHypothesisClass p)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (relabelHypothesisClass p) ≤ ε}) :=
  (relabelGroupCheck_localToGlobal_prime (p := p)).toLocalToGlobalCert fun _ hf =>
    rej_eq_zero_of_forall (relabelGroupCheck_of_mem_relabelHypothesisClass hf)

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries`** for prime-order relabelled
modular addition via `relabelGroupCheck`. -/
def relabelGroupTesterCert (p : ℕ) [Fact (Nat.Prime p)] (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (ZMod p × ZMod p → ZMod p)
      (Fin m₀ → (ZMod p × ZMod p × ZMod p) × Bool)
      (relabelHypothesisClass p)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (relabelHypothesisClass p) ≤ ε}) :=
  localCheckTesterCert (relabelGroupCheck_localToGlobal_prime (p := p))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (relabelGroupCheck_of_mem_relabelHypothesisClass hf))
    m₀ τ₀ hτ₀

/-- **`Problems.BlackBoxTesterCert` on fixed-population deterministic `Setup` fibers** for
prime-order relabelled modular addition at `AccessModel.queries`. -/
def relabelGroupSetupTesterCert (p : ℕ) [Fact (Nat.Prime p)]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert
      (DetSetupFiber (ZMod p × ZMod p) (ZMod p) O Θ U T D
        (uniformOn (Set.univ : Set (ZMod p × ZMod p))))
      (Fin m₀ → (ZMod p × ZMod p × ZMod p) × Bool)
      {s | s.val ∈ (TaskIn (relabelHypothesisClass p) :
        Region (ZMod p × ZMod p) (ZMod p) O Θ U T D)}
      (fun ε => {s | s.val ∈ (NearDetTask ε (relabelHypothesisClass p) :
        Region (ZMod p × ZMod p) (ZMod p) O Θ U T D)}) :=
  localCheckSetupTesterCert (relabelGroupCheck_localToGlobal_prime (p := p))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (relabelGroupCheck_of_mem_relabelHypothesisClass hf))
    m₀ τ₀ hτ₀

/-- Prime-order relabelled modular addition is `Problems.IsBlackBoxTestable` at
`AccessModel.queries`. -/
theorem relabelGroup_isBlackBoxTestable (p : ℕ) [Fact (Nat.Prime p)]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (relabelHypothesisClass p)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (relabelHypothesisClass p) ≤ ε}) :=
  localCheck_isBlackBoxTestable (relabelGroupCheck_localToGlobal_prime (p := p))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (relabelGroupCheck_of_mem_relabelHypothesisClass hf))
    m₀ τ₀ hτ₀

/-- **`Problems.NearTransferContract`** (`TransferChannel.fixedParam`) for relabelled modular
addition on uniform deterministic `Objects.Setup` fibers. -/
def relabelGroup_nearTransferContract (p : ℕ) [NeZero p]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (θ : Θ) (B : ℝ) (hB0 : 0 ≤ B) :
    NearTransferContract
      (DetSetupFiber (ZMod p × ZMod p) (ZMod p) O Θ U T D
        (uniformOn (Set.univ : Set (ZMod p × ZMod p)))) :=
  detFiberTransferContract (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelHypothesisClass p) (fun _ _ => measurable_of_countable _) θ B hB0

/-- **End-to-end fixed-parameter composition** for prime-order relabelled modular addition wired
directly through `Problems.tester_compose_nearTransfer`. -/
theorem relabelGroup_tester_compose_transfer {p : ℕ} [Fact (Nat.Prime p)]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (m₀ : ℕ) (τ₀ t : ℝ) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t)
    (s : DetSetupFiber (ZMod p × ZMod p) (ZMod p) O Θ U T D
      (uniformOn (Set.univ : Set (ZMod p × ZMod p))))
    (hreg : s.val ∈ DetRiskRegular B θ)
    (hretask : s.val ∈ DetRetaskBound (relabelHypothesisClass p) θ b) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m₀).map
        (queryOutcomeMap relabelGroupCheck s.target (m₀ := m₀)))
        {ω | acceptsTranscript τ₀ ω ∧
          b + B * (((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ₀ + t)).toReal < realRisk s.val θ} ≤
      ENNReal.ofReal (Real.exp (-2 * m₀ * t ^ 2)) :=
  fixedParam_tester_compose_transfer (fun _ _ => measurable_of_countable _)
    (ENNReal.natCast_ne_top (p ^ 3))
    (relabelGroupCheck_localToGlobal_prime (p := p))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (relabelGroupCheck_of_mem_relabelHypothesisClass hf))
    θ b B hB0 m₀ τ₀ t hτ₀ ht s hreg hretask

end HoeffdingBridge

/-! ## 5. Dimension-Free (`O(1)`) `LocalToGlobal` for Commutativity, Certificates & Dominance -/

section SharpCommutativity

/-- The set of all commutative binary operations on `ZMod p`. -/
def symmetricClass (p : ℕ) : Set (ZMod p × ZMod p → ZMod p) :=
  {g | ∀ a b : ZMod p, g (a, b) = g (b, a)}

theorem relabelHypothesisClass_subset_symmetricClass {p : ℕ} [NeZero p] :
    relabelHypothesisClass p ⊆ symmetricClass p := by
  rintro f ⟨π, rfl⟩ a b
  exact relabelTarget_comm π a b

/-- **Tight dimension-free `LocalToGlobal` for `commCheck` (constant `1 / 2`, independent of `p`)**:
symmetrizing along the upper triangle `a.val ≤ b.val` modifies at most one entry from every
disagreeing unordered pair `{a, b}`. -/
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
  let V : Finset (ZMod p × ZMod p) := Finset.univ.filter fun pair => ¬ commCheck f pair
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

/-- **Constant-factor (`c = 1`, independent of `p`) `LocalToGlobal` for `commCheck`**:
weakening of `commCheck_localToGlobal_half`. -/
theorem commCheck_localToGlobal_const {p : ℕ} [NeZero p] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      commCheck (symmetricClass p) 1 := by
  refine commCheck_localToGlobal_half.mono_const ?_
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 := ENNReal.ofReal_one

/-- **Sharp dimension-free Hoeffding localization for `commCheck`**: acceptance at threshold `τ`
while `f` is farther than `(1 / 2) * (τ + t)` from `symmetricClass p` has probability at most
`exp (-2 * m * t²)`, completely independent of `p`. -/
theorem locate_comm_sharp {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p)
    {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) m
        {qs | Accepts commCheck f τ qs ∧
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (symmetricClass p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p))) (τ := τ)
    commCheck_localToGlobal_half (f := f) (Set.toFinite _).measurableSet ht m

/-- **Dimension-free `O(1 / ε² log (1 / δ))` query complexity for commutativity testing**: with
`m ≥ log (1 / δ) / (8 * ε²)` uniform pair queries (independent of `p`), zero-threshold `commCheck`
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

/-- **`Problems.LocalToGlobalCert`** for the genuine 2-query local commutativity tester
`commCheck` (`c = 1 / 2`, dimension-free). -/
def commCheckLocalToGlobalCert (p : ℕ) [NeZero p] :
    LocalToGlobalCert (ZMod p × ZMod p → ZMod p) (symmetricClass p)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (symmetricClass p) ≤ ε}) :=
  (commCheck_localToGlobal_half (p := p)).toLocalToGlobalCert fun _ hf =>
    rej_eq_zero_of_forall fun pair => hf pair.1 pair.2

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries`** for `commCheck` (`c = 1 / 2`). -/
def commCheckTesterCert (p : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (ZMod p × ZMod p → ZMod p)
      (Fin m₀ → (ZMod p × ZMod p) × Bool)
      (symmetricClass p)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (symmetricClass p) ≤ ε}) :=
  localCheckTesterCert (commCheck_localToGlobal_half (p := p))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall fun pair => hf pair.1 pair.2)
    m₀ τ₀ hτ₀

/-- Commutative binary operations on `ZMod p` are `Problems.IsBlackBoxTestable` at
`AccessModel.queries` with dimension-free constant `1 / 2`. -/
theorem commCheck_isBlackBoxTestable (p : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (symmetricClass p)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (symmetricClass p) ≤ ε}) :=
  localCheck_isBlackBoxTestable (commCheck_localToGlobal_half (p := p))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall fun pair => hf pair.1 pair.2)
    m₀ τ₀ hτ₀

/-- **Consolidated `π`-invariance summary for `GroupLawTester`**: every component local check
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

/-! ## 6. `TheoremFamily` Exports & Kernel-Checked Intra-Slice `Dominates` -/

/-- `TheoremFamily` for prime-order relabelled modular addition localization on `Objects.Setup`. -/
def relabelGroupLocate_theoremFamily (p : ℕ) [Fact (Nat.Prime p)]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup (ZMod p × ZMod p) (ZMod p) O Θ U T D) :=
  locateNear_theoremFamily relabelGroupCheck (relabelHypothesisClass p) ((p ^ 3 : ℕ) : ℝ≥0∞)
    (relabelGroupCheck_localToGlobal_prime (p := p))
    (fun _ => (Set.toFinite _).measurableSet) τ t ht m

/-- `TheoremFamily` for sharp (`c = 1 / 2`) dimension-free commutativity `LocalToGlobal`. -/
def commCheck_half_theoremFamily (p : ℕ) [NeZero p] :
    TheoremFamily (ZMod p × ZMod p → ZMod p) where
  region := Set.univ
  conclusion := fun f =>
    distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (symmetricClass p) ≤
      ENNReal.ofReal (1 / 2) *
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) commCheck f
  family := .bridge
  signature :=
    { observable := .bridgeTestability
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun f _ => commCheck_localToGlobal_half f

/-- `TheoremFamily` for constant (`c = 1`) commutativity `LocalToGlobal`. -/
def commCheck_const_theoremFamily (p : ℕ) [NeZero p] :
    TheoremFamily (ZMod p × ZMod p → ZMod p) where
  region := Set.univ
  conclusion := fun f =>
    distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (symmetricClass p) ≤
      1 * rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) commCheck f
  family := .bridge
  signature :=
    { observable := .bridgeTestability
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun f _ => commCheck_localToGlobal_const f

/-- **Kernel-checked `Problems.Dominates`**: sharp `commCheck_localToGlobal_half` (`c = 1 / 2`)
dominates `commCheck_localToGlobal_const` (`c = 1`) on every binary operation `ZMod p × ZMod p → ZMod p`. -/
theorem commCheck_half_dominates_const (p : ℕ) [NeZero p] :
    Dominates
      (commCheck_half_theoremFamily p).toClaimSpec
      (commCheck_const_theoremFamily p).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun f _ h => h.trans (mul_le_mul_of_nonneg_right ?_ (zero_le))⟩
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 := ENNReal.ofReal_one

end SharpCommutativity

end OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLawTester
