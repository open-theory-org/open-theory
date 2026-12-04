import Assumptions.Instances.FoldedModularAddition
import Assumptions.Architecture
import Assumptions.Algorithm
import Bridge.Tester
import Bridge.Transfer
import Bridge.Limits
import Bridge.Instances.ModArith.GroupLawTester
import Bridge.Generative.Rules
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-! # Compositional `(π_in, π_out)`-Invariant Structural Verifier & Local Commutativity Tester for Folded Modular Addition (`M3-A2`)

Task 1's `π`-invariant group-law tester (`Bridge.Generative.GroupLawTester`) relies on left
cancellation (`leftCancelCheck`) and therefore **strictly rejects** Task 2's composed target
`foldedModAdd p q (a, b) = ((a + b : ZMod p).val : ZMod q)` for every `q < p`
(`groupLawTester_rejects_foldedModAdd`, with violation probability at least `1 / p³`).

This module develops two strictly distinct `(π_in, π_out)`-invariant verification mechanisms
alongside quantitative Bridge boundaries for Task 2 (`foldedHypothesisClass p q`, primes `q < p`):

1. **Failure of Task 1's tester on Task 2:** `foldedModAdd p q` (and every `f ∈ foldedHypothesisClass p q`)
   violates left cancellation with uniform rejection rate at least `1 / p³`; lifting `foldedModAdd p q`
   into `ZMod p` likewise fails `GroupLawTester.relabelGroupCheck` with rate at least `1 / p³`
   (`groupLawTester_rejects_foldedModAdd`, `liftFoldedModAdd_not_mem_hypothesisClass`).
2. **Genuine 2-query local tester (`foldedCommCheck` / `locate_foldedMod_comm`):**
   * `foldedCommCheck` (and computable `foldedCommCheckBool`) is a **genuine 2-query local property
     tester** (`f (a, b) = f (b, a)`), with sharp dimension-free `LocalToGlobal` constant `1/2`
     independent of `p, q` (`foldedCommCheck_localToGlobal_half`) and `O(1/ε² log(1/δ))` query
     complexity (`locate_foldedMod_comm`, parallel to Task 1's `GroupLawTester.locate_comm_sharp` /
     `GroupLawTester.locate_comm_sharp_query_complexity`).
3. **Full-table `(π_in, π_out)`-invariant structural verifier (`foldedStructuralCheck` /
   `locate_foldedMod_prime`) — NOT an `O(1)`-query local property tester:**
   * `foldedRowHistogramCheck`: single-row exact unbalanced fiber histogram (`p % q` heavy outputs
     of cardinality `p / q + 1` and `q - p % q` light outputs of cardinality `p / q`; inspects all
     `p` entries of row `a`).
   * `foldedSeamBalanceCheck`: pairwise row distinctness (`a ≠ b → rowAgreeCard f a b < p`) and
     exact degree-2 peak-overlap neighbourhood (`#{u | rowAgreeCard f a u = p - q} = 2`; inspects
     all `p²` table entries).
   * `foldedFactorCheck` & combined `foldedStructuralCheck`: canonical peak-overlap `p`-cycle and
     carry-seam anchor reconstruction verifying exact cyclic-group + folding factorization without
     knowing `(π_in, π_out)`. Because each check evaluates `rowFiberCard` / `rowAgreeCard` across
     all `p²` table entries and quantifies over `σ : Equiv.Perm (ZMod p)` (`O(p!)` permutation
     search per check), `foldedStructuralCheck` / `locate_foldedMod_prime` is a **full-table
     `(π_in, π_out)`-invariant structural verifier (`p²` queries & `O(p!)` permutation search per
     check; counting `LocalToGlobal` constant `p³`), NOT an `O(1)`-query local property tester**.
   Every check and uniform rejection rate is strictly invariant under all
   `(π_in, π_out) ∈ Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q)`
   (`foldedCommCheck_relabel_invariant`, `foldedStructuralCheck_relabel_invariant`,
   `rej_foldedStructuralCheck_relabelFoldedOp`).
4. **Exact prime characterization, completeness & counting `LocalToGlobal` (`c = p³`):** for primes
   `q < p`, `f ∈ foldedHypothesisClass p q ↔ ∀ t, foldedStructuralCheck f t`
   (`mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck`), yielding perfect completeness
   (`foldedModTester_complete`) and counting `LocalToGlobal` with constant `p ^ 3`
   (`foldedModTester_localToGlobal`).
5. **Hoeffding localization & quantitative `NearTransfer`:** `locate_foldedMod_comm` (genuine
   2-query local tester, dimension-free constant `1/2`, `O(1/ε² log(1/δ))` query complexity),
   `locate_foldedMod_prime` & `locate_foldedMod_near_prime` (full-table structural verifier with
   `p²` queries & `O(p!)` permutation search per check and counting constant `p³`, NOT an
   `O(1)`-query local tester), and `foldedMod_near_risk_transfer`.
6. **White-box checkability & sample-access impossibility boundaries:** decidable white-box
   certification for sequentially composed `Models.Grammar.Arch` terms, TorchLean optimizer steps,
   and `Objective.Bounded01` loss alongside `provablyUntestable` sample-access indistinguishability
   of `Sampling.IID` from `Sampling.MixtureOfIID` on `foldedModAddSetting`
   (`foldedMod_whitebox_and_untestable_boundaries`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open scoped Classical ENNReal

namespace OpenTheory.Bridge.Generative.FoldedModTester

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Bridge
open OpenTheory.Bridge.Generative

/-! ## Section 1: Why Task 1's `GroupLawTester` fails on Task 2 (`q < p`) -/

section Task1Failure

/-- Canonical injection of `foldedModAdd p q : ZMod p × ZMod p → ZMod q` into `ZMod p` via the
canonical residue representative `y.val ∈ {0, …, q - 1}`. -/
def liftFoldedModAdd (p q : ℕ) [NeZero p] [NeZero q] (x : ZMod p × ZMod p) : ZMod p :=
  ((foldedModAdd p q x).val : ZMod p)

/-- Direct left-cancellation check on a binary operation `ZMod p × ZMod p → ZMod q`. -/
def foldedLeftCancelCheck {p q : ℕ} (f : ZMod p × ZMod p → ZMod q)
    (t : ZMod p × ZMod p × ZMod p) : Prop :=
  f (t.1, t.2.1) = f (t.1, t.2.2) → t.2.1 = t.2.2

/-- When `q < p`, lifting outputs from `ZMod q` into `ZMod p` preserves equality exactly. -/
theorem liftFoldedModAdd_eq_iff {p q : ℕ} [NeZero p] [NeZero q] (hqp : q < p)
    (x₁ x₂ : ZMod p × ZMod p) :
    liftFoldedModAdd p q x₁ = liftFoldedModAdd p q x₂ ↔
      foldedModAdd p q x₁ = foldedModAdd p q x₂ := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    unfold liftFoldedModAdd at hval
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hqp),
      Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hqp)] at hval
    exact ZMod.val_injective q hval
  · intro h
    simp [liftFoldedModAdd, h]

/-- **Why Task 1's `GroupLawTester` rejects Task 2 (`q < p`):** `foldedModAdd p q` strictly violates
left cancellation (`∃ a b₁ b₂, b₁ ≠ b₂ ∧ foldedModAdd p q (a, b₁) = foldedModAdd p q (a, b₂)`),
causing BOTH direct left-cancellation testing on `foldedModAdd p q` and Task 1's
`GroupLawTester.relabelGroupCheck` on `liftFoldedModAdd p q` to reject with probability at least
`1 / p³`. -/
theorem groupLawTester_rejects_foldedModAdd {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hqp : qMod < p) :
    (∃ a b₁ b₂ : ZMod p,
      b₁ ≠ b₂ ∧ foldedModAdd p qMod (a, b₁) = foldedModAdd p qMod (a, b₂)) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        foldedLeftCancelCheck (foldedModAdd p qMod) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        GroupLawTester.relabelGroupCheck (liftFoldedModAdd p qMod) := by
  have hex := foldedModAdd_not_left_cancel p qMod hqp
  obtain ⟨a, b₁, b₂, hne, heq⟩ := hex
  have hcard_univ : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  have hp3_nonneg : (0 : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfail_direct : ¬ foldedLeftCancelCheck (foldedModAdd p qMod) (a, b₁, b₂) :=
    fun h => hne (h heq)
  have hfail_lift : ¬ GroupLawTester.relabelGroupCheck (liftFoldedModAdd p qMod) (a, b₁, b₂) := by
    intro hgrp
    have hl := hgrp.2.2
    unfold GroupLawTester.leftCancelCheck at hl
    exact hne (hl ((liftFoldedModAdd_eq_iff hqp (a, b₁) (a, b₂)).mpr heq))
  have hrej_direct :
      ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
          foldedLeftCancelCheck (foldedModAdd p qMod) := by
    rw [rej_uniformOn, hcard_univ]
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right ?_ hp3_nonneg
    have hpos : 1 ≤ (Finset.univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ¬ foldedLeftCancelCheck (foldedModAdd p qMod) t)).card :=
      Finset.card_pos.mpr ⟨(a, b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail_direct⟩⟩
    exact_mod_cast hpos
  have hrej_lift :
      ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
          GroupLawTester.relabelGroupCheck (liftFoldedModAdd p qMod) := by
    rw [rej_uniformOn, hcard_univ]
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right ?_ hp3_nonneg
    have hpos : 1 ≤ (Finset.univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ¬ GroupLawTester.relabelGroupCheck (liftFoldedModAdd p qMod) t)).card :=
      Finset.card_pos.mpr ⟨(a, b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail_lift⟩⟩
    exact_mod_cast hpos
  exact ⟨⟨a, b₁, b₂, hne, heq⟩, hrej_direct, hrej_lift⟩

/-- Lifting `foldedModAdd p qMod` into `ZMod p` for `qMod < p` never lies in Task 1's
`hypothesisClass p`. -/
theorem liftFoldedModAdd_not_mem_hypothesisClass {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hqp : qMod < p) :
    liftFoldedModAdd p qMod ∉
      OpenTheory.Assumptions.Instances.RelabelledModularAddition.hypothesisClass p := by
  intro hmem
  have hall := GroupLawTester.relabelGroupCheck_of_mem_hypothesisClass hmem
  obtain ⟨a, b₁, b₂, hne, heq⟩ := foldedModAdd_not_left_cancel p qMod hqp
  have hl := (hall (a, b₁, b₂)).2.2
  unfold GroupLawTester.leftCancelCheck at hl
  exact hne (hl ((liftFoldedModAdd_eq_iff hqp (a, b₁) (a, b₂)).mpr heq))

end Task1Failure

/-! ## Section 2: Purely `(π_in, π_out)`-invariant 2-query local check & full-table structural verifier -/

section Checks

variable {p q : ℕ}

/-- Relabel an arbitrary binary operation `f : ZMod p × ZMod p → ZMod q` by an input permutation
`π_in` and an output permutation `π_out`. -/
def relabelFoldedOp (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) : ZMod p × ZMod p → ZMod q :=
  fun x => π_out (f (π_in.symm x.1, π_in.symm x.2))

theorem relabelFoldedOp_foldedModAdd [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    relabelFoldedOp π_in π_out (foldedModAdd p q) = relabelFoldedTarget π_in π_out := rfl

/-- **Genuine 2-query local commutativity tester** on `ZMod p × ZMod p → ZMod q`: evaluates only
`f (a, b)` and `f (b, a)` (2 queries per check; dimension-free `LocalToGlobal` constant `1/2` and
`O(1/ε² log(1/δ))` query complexity, matching `GroupLawTester.locate_comm_sharp`). Contrast with
the full-table structural verifier `foldedStructuralCheck` below. -/
def foldedCommCheck (f : ZMod p × ZMod p → ZMod q) (q_pair : ZMod p × ZMod p) : Prop :=
  f (q_pair.1, q_pair.2) = f (q_pair.2, q_pair.1)

/-- Computable Boolean counterpart of `foldedCommCheck` (2 oracle queries per pair). -/
def foldedCommCheckBool (f : ZMod p × ZMod p → ZMod q) (q_pair : ZMod p × ZMod p) : Bool :=
  decide (f (q_pair.1, q_pair.2) = f (q_pair.2, q_pair.1))

theorem foldedCommCheckBool_eq_true_iff (f : ZMod p × ZMod p → ZMod q)
    (q_pair : ZMod p × ZMod p) :
    foldedCommCheckBool f q_pair = true ↔ foldedCommCheck f q_pair := by
  unfold foldedCommCheckBool foldedCommCheck
  rw [decide_eq_true_eq]

/-- Exact `(π_in, π_out)`-invariance of `foldedCommCheck`. -/
theorem foldedCommCheck_relabel_invariant
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a b : ZMod p) :
    foldedCommCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b) ↔
      foldedCommCheck f (a, b) := by
  simp [foldedCommCheck, relabelFoldedOp]

/-- Exact `(π_in, π_out)`-invariance of `foldedLeftCancelCheck`. -/
theorem foldedLeftCancelCheck_relabel_invariant
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a b c : ZMod p) :
    foldedLeftCancelCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b, π_in c) ↔
      foldedLeftCancelCheck f (a, b, c) := by
  simp [foldedLeftCancelCheck, relabelFoldedOp]

section StructuralChecks

variable [NeZero p]

/-- Row fiber size `#{b : ZMod p | f (a, b) = y}` for row `a` and output label `y`. -/
def rowFiberCard (f : ZMod p × ZMod p → ZMod q) (a : ZMod p) (y : ZMod q) : ℕ :=
  (Finset.univ.filter fun b : ZMod p => f (a, b) = y).card

/-- Pairwise row-agreement count `#{c : ZMod p | f (a, c) = f (b, c)}`. -/
def rowAgreeCard (f : ZMod p × ZMod p → ZMod q) (a b : ZMod p) : ℕ :=
  (Finset.univ.filter fun c : ZMod p => f (a, c) = f (b, c)).card

theorem rowFiberCard_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a : ZMod p) (y : ZMod q) :
    rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) (π_out y) = rowFiberCard f a y := by
  unfold rowFiberCard
  refine Finset.card_bij (fun b _ => π_in.symm b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := congrArg π_out.symm hb.2
    simpa [relabelFoldedOp] using h1
  · intro b₁ _ b₂ _ h
    exact π_in.symm.injective h
  · intro b' hb'
    rw [Finset.mem_filter] at hb'
    refine ⟨π_in b', ?_, π_in.symm_apply_apply b'⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [relabelFoldedOp, hb'.2]

theorem rowAgreeCard_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a b : ZMod p) :
    rowAgreeCard (relabelFoldedOp π_in π_out f) (π_in a) (π_in b) = rowAgreeCard f a b := by
  unfold rowAgreeCard
  refine Finset.card_bij (fun c _ => π_in.symm c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := congrArg π_out.symm hc.2
    simpa [relabelFoldedOp] using h1
  · intro c₁ _ c₂ _ h
    exact π_in.symm.injective h
  · intro c' hc'
    rw [Finset.mem_filter] at hc'
    refine ⟨π_in c', ?_, π_in.symm_apply_apply c'⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [relabelFoldedOp, hc'.2]

/-- **Single-row unbalanced histogram check (reads all `p` entries of row `a`):** every row `a` has
only fiber sizes `p / q` and `p / q + 1`, with exactly `p % q` heavy outputs occurring `p / q + 1`
times (and therefore `q - p % q` light outputs occurring `p / q` times). -/
def foldedRowHistogramCheck [NeZero q] (f : ZMod p × ZMod p → ZMod q) (a : ZMod p) : Prop :=
  (∀ y : ZMod q, rowFiberCard f a y = p / q ∨ rowFiberCard f a y = p / q + 1) ∧
  (Finset.univ.filter fun y : ZMod q => rowFiberCard f a y = p / q + 1).card = p % q

/-- **Pairwise row-distinctness & peak-overlap seam balance check (inspects all `p²` table
entries):** distinct rows disagree somewhere (`rowAgreeCard f a b < p`) and every row has exact
degree `2` in the peak-overlap graph `rowAgreeCard f a u = p - q`. -/
def foldedSeamBalanceCheck (f : ZMod p × ZMod p → ZMod q) (q_pair : ZMod p × ZMod p) : Prop :=
  (q_pair.1 ≠ q_pair.2 → rowAgreeCard f q_pair.1 q_pair.2 < p) ∧
  (Finset.univ.filter fun u : ZMod p => rowAgreeCard f q_pair.1 u = p - q).card = 2

/-- A permutation `σ : Equiv.Perm (ZMod p)` is a directed peak-overlap cycle anchored at `a` when
`σ 0 = a` and every `q`-step `(σ k, σ (k + q))` achieves peak row agreement `p - q`. -/
def IsPeakCycle (f : ZMod p × ZMod p → ZMod q) (a : ZMod p) (σ : Equiv.Perm (ZMod p)) : Prop :=
  σ 0 = a ∧ ∀ k : ZMod p, rowAgreeCard f (σ k) (σ (k + (q : ZMod p))) = p - q

/-- Along row `σ 0` indexed by `σ`, `s₀` is a carry-seam entry anchor when `s₀` satisfies
`q`-step agreement while `s₀ - 1` violates it. -/
def IsSeamAnchor (f : ZMod p × ZMod p → ZMod q) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) : Prop :=
  f (σ 0, σ s₀) = f (σ 0, σ (s₀ + (q : ZMod p))) ∧
  f (σ 0, σ (s₀ - 1)) ≠ f (σ 0, σ (s₀ - 1 + (q : ZMod p)))

/-- Output-alphabet bijectivity decoded directly from the `q` residues after the carry-seam anchor
`s₀` along row `σ 0`. -/
def IsOutputDecode (f : ZMod p × ZMod p → ZMod q) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) : Prop :=
  Function.Injective (fun y : ZMod q => f (σ 0, σ (s₀ + (y.val : ZMod p))))

/-- **Canonical latent cyclic-group + folding factorization check on a triple `(a, b, c)`
(full-table check: `p²` queries & `O(p!)` permutation search over `Equiv.Perm (ZMod p)`):**
at row anchor `a = t.1`, there exists an anchored peak-overlap cycle + carry-seam anchor with
injective output decoding, and EVERY valid `(σ, s₀)` at `t.1` predicts `f (t.2.1, t.2.2)` via the
exact `foldMod p q` law on cyclic coordinates. Because `IsPeakCycle` reads all `p²` table entries
and this predicate quantifies over `Equiv.Perm (ZMod p)`, it is a full-table structural verifier
and NOT an `O(1)`-query local check. -/
def foldedFactorCheck [NeZero q] (f : ZMod p × ZMod p → ZMod q)
    (t : ZMod p × ZMod p × ZMod p) : Prop :=
  (∃ σ : Equiv.Perm (ZMod p), ∃ s₀ : ZMod p,
    IsPeakCycle f t.1 σ ∧ IsSeamAnchor f σ s₀ ∧ IsOutputDecode f σ s₀) ∧
  (∀ σ : Equiv.Perm (ZMod p), ∀ s₀ : ZMod p,
    IsPeakCycle f t.1 σ → IsSeamAnchor f σ s₀ →
      f (t.2.1, t.2.2) =
        f (σ 0, σ (s₀ + ((foldMod p q (σ.symm t.2.1 + σ.symm t.2.2 - s₀)).val : ZMod p))))

/-- **Full-table `(π_in, π_out)`-invariant structural verifier for Task 2 (`M3-A2`) — NOT an
`O(1)`-query local property tester:** combines commutativity, row-fiber histogram balance (`p`
entries), pairwise row distinctness & peak-overlap degree (`p²` entries), and latent cyclic-group
folding factorization (`p²` queries & `O(p!)` permutation search over `Equiv.Perm (ZMod p)` per
check; counting `LocalToGlobal` constant `p³`). Contrast explicitly with `foldedCommCheck` /
`locate_foldedMod_comm` (and `GroupLawTester.locate_comm_sharp`), which IS a genuine **2-query
local tester with dimension-free constant `1/2` and `O(1/ε² log(1/δ))` query complexity**. -/
def foldedStructuralCheck [NeZero q] (f : ZMod p × ZMod p → ZMod q)
    (t : ZMod p × ZMod p × ZMod p) : Prop :=
  foldedCommCheck f (t.1, t.2.1) ∧
  foldedRowHistogramCheck f t.1 ∧
  foldedSeamBalanceCheck f (t.1, t.2.1) ∧
  foldedFactorCheck f t

theorem foldedRowHistogramCheck_relabel_invariant [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a : ZMod p) :
    foldedRowHistogramCheck (relabelFoldedOp π_in π_out f) (π_in a) ↔
      foldedRowHistogramCheck f a := by
  unfold foldedRowHistogramCheck
  have h1 :
      (∀ y : ZMod q,
        rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) y = p / q ∨
        rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) y = p / q + 1) ↔
      (∀ y : ZMod q, rowFiberCard f a y = p / q ∨ rowFiberCard f a y = p / q + 1) := by
    constructor
    · intro h y
      simpa [rowFiberCard_relabelFoldedOp] using h (π_out y)
    · intro h y
      have hrf := rowFiberCard_relabelFoldedOp π_in π_out f a (π_out.symm y)
      rw [Equiv.apply_symm_apply] at hrf
      rw [hrf]
      exact h (π_out.symm y)
  have hcard :
      (Finset.univ.filter fun y : ZMod q =>
        rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) y = p / q + 1).card =
      (Finset.univ.filter fun y : ZMod q => rowFiberCard f a y = p / q + 1).card := by
    refine Finset.card_bij (fun y _ => π_out.symm y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := rowFiberCard_relabelFoldedOp π_in π_out f a (π_out.symm y)
      simp only [Equiv.apply_symm_apply] at h
      rw [← h]
      exact hy.2
    · intro y₁ _ y₂ _ h
      exact π_out.symm.injective h
    · intro y' hy'
      rw [Finset.mem_filter] at hy'
      refine ⟨π_out y', ?_, π_out.symm_apply_apply y'⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rowFiberCard_relabelFoldedOp]
      exact hy'.2
  rw [h1, hcard]

theorem foldedSeamBalanceCheck_relabel_invariant
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a b : ZMod p) :
    foldedSeamBalanceCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b) ↔
      foldedSeamBalanceCheck f (a, b) := by
  unfold foldedSeamBalanceCheck
  have h1 :
      (π_in a ≠ π_in b → rowAgreeCard (relabelFoldedOp π_in π_out f) (π_in a) (π_in b) < p) ↔
      (a ≠ b → rowAgreeCard f a b < p) := by
    rw [rowAgreeCard_relabelFoldedOp, π_in.injective.ne_iff]
  have hcard :
      (Finset.univ.filter fun u : ZMod p =>
        rowAgreeCard (relabelFoldedOp π_in π_out f) (π_in a) u = p - q).card =
      (Finset.univ.filter fun u : ZMod p => rowAgreeCard f a u = p - q).card := by
    refine Finset.card_bij (fun u _ => π_in.symm u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := rowAgreeCard_relabelFoldedOp π_in π_out f a (π_in.symm u)
      simp only [Equiv.apply_symm_apply] at h
      rw [← h]
      exact hu.2
    · intro u₁ _ u₂ _ h
      exact π_in.symm.injective h
    · intro u' hu'
      rw [Finset.mem_filter] at hu'
      refine ⟨π_in u', ?_, π_in.symm_apply_apply u'⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rowAgreeCard_relabelFoldedOp]
      exact hu'.2
  rw [h1, hcard]

private theorem isPeakCycle_relabel_iff
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a : ZMod p) (σ : Equiv.Perm (ZMod p)) :
    IsPeakCycle (relabelFoldedOp π_in π_out f) (π_in a) (σ.trans π_in) ↔
      IsPeakCycle f a σ := by
  unfold IsPeakCycle
  simp only [Equiv.trans_apply, π_in.injective.eq_iff, rowAgreeCard_relabelFoldedOp]

omit [NeZero p] in
private theorem isSeamAnchor_relabel_iff
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) :
    IsSeamAnchor (relabelFoldedOp π_in π_out f) (σ.trans π_in) s₀ ↔
      IsSeamAnchor f σ s₀ := by
  unfold IsSeamAnchor
  simp [relabelFoldedOp, Equiv.trans_apply]

omit [NeZero p] in
private theorem isOutputDecode_relabel_iff
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) :
    IsOutputDecode (relabelFoldedOp π_in π_out f) (σ.trans π_in) s₀ ↔
      IsOutputDecode f σ s₀ := by
  unfold IsOutputDecode
  constructor
  · intro h y₁ y₂ heq
    apply h
    simp [relabelFoldedOp, Equiv.trans_apply, heq]
  · intro h y₁ y₂ heq
    apply h
    simp only [relabelFoldedOp, Equiv.trans_apply, Equiv.symm_apply_apply] at heq
    exact π_out.injective heq

theorem foldedFactorCheck_relabel_invariant [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a b c : ZMod p) :
    foldedFactorCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b, π_in c) ↔
      foldedFactorCheck f (a, b, c) := by
  unfold foldedFactorCheck
  have hex :
      (∃ σ : Equiv.Perm (ZMod p), ∃ s₀ : ZMod p,
        IsPeakCycle (relabelFoldedOp π_in π_out f) (π_in a) σ ∧
        IsSeamAnchor (relabelFoldedOp π_in π_out f) σ s₀ ∧
        IsOutputDecode (relabelFoldedOp π_in π_out f) σ s₀) ↔
      (∃ σ : Equiv.Perm (ZMod p), ∃ s₀ : ZMod p,
        IsPeakCycle f a σ ∧ IsSeamAnchor f σ s₀ ∧ IsOutputDecode f σ s₀) := by
    constructor
    · rintro ⟨σ', s₀, hcyc, hseam, hdec⟩
      let σ : Equiv.Perm (ZMod p) := σ'.trans π_in.symm
      have hσ : σ.trans π_in = σ' := by
        ext x; simp [σ]
      rw [← hσ] at hcyc hseam hdec
      exact ⟨σ, s₀,
        (isPeakCycle_relabel_iff π_in π_out f a σ).mp hcyc,
        (isSeamAnchor_relabel_iff π_in π_out f σ s₀).mp hseam,
        (isOutputDecode_relabel_iff π_in π_out f σ s₀).mp hdec⟩
    · rintro ⟨σ, s₀, hcyc, hseam, hdec⟩
      exact ⟨σ.trans π_in, s₀,
        (isPeakCycle_relabel_iff π_in π_out f a σ).mpr hcyc,
        (isSeamAnchor_relabel_iff π_in π_out f σ s₀).mpr hseam,
        (isOutputDecode_relabel_iff π_in π_out f σ s₀).mpr hdec⟩
  have hall :
      (∀ σ : Equiv.Perm (ZMod p), ∀ s₀ : ZMod p,
        IsPeakCycle (relabelFoldedOp π_in π_out f) (π_in a) σ →
        IsSeamAnchor (relabelFoldedOp π_in π_out f) σ s₀ →
          relabelFoldedOp π_in π_out f (π_in b, π_in c) =
            relabelFoldedOp π_in π_out f
              (σ 0, σ (s₀ + ((foldMod p q (σ.symm (π_in b) + σ.symm (π_in c) - s₀)).val : ZMod p)))) ↔
      (∀ σ : Equiv.Perm (ZMod p), ∀ s₀ : ZMod p,
        IsPeakCycle f a σ → IsSeamAnchor f σ s₀ →
          f (b, c) =
            f (σ 0, σ (s₀ + ((foldMod p q (σ.symm b + σ.symm c - s₀)).val : ZMod p)))) := by
    constructor
    · intro h σ s₀ hcyc hseam
      have h1 := h (σ.trans π_in) s₀
        ((isPeakCycle_relabel_iff π_in π_out f a σ).mpr hcyc)
        ((isSeamAnchor_relabel_iff π_in π_out f σ s₀).mpr hseam)
      simp only [relabelFoldedOp, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply] at h1
      exact π_out.injective h1
    · intro h σ' s₀ hcyc hseam
      let σ : Equiv.Perm (ZMod p) := σ'.trans π_in.symm
      have hσ : σ.trans π_in = σ' := by
        ext x; simp [σ]
      rw [← hσ] at hcyc hseam ⊢
      have h1 := h σ s₀
        ((isPeakCycle_relabel_iff π_in π_out f a σ).mp hcyc)
        ((isSeamAnchor_relabel_iff π_in π_out f σ s₀).mp hseam)
      simp only [relabelFoldedOp, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply]
      exact congrArg π_out h1
  rw [hex, hall]

/-- **Exact `(π_in, π_out)`-invariance of `foldedStructuralCheck`:** relabelling inputs by any
`π_in ∈ Equiv.Perm (ZMod p)` and outputs by any `π_out ∈ Equiv.Perm (ZMod q)` preserves
`foldedStructuralCheck` point-by-point. -/
theorem foldedStructuralCheck_relabel_invariant [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) (a b c : ZMod p) :
    foldedStructuralCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b, π_in c) ↔
      foldedStructuralCheck f (a, b, c) := by
  unfold foldedStructuralCheck
  rw [foldedCommCheck_relabel_invariant, foldedRowHistogramCheck_relabel_invariant,
    foldedSeamBalanceCheck_relabel_invariant, foldedFactorCheck_relabel_invariant]

/-- Exact `(π_in, π_out)`-invariance of the uniform commutativity violation rate. -/
theorem rej_foldedCommCheck_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) foldedCommCheck
        (relabelFoldedOp π_in π_out f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) foldedCommCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij (fun (x : ZMod p × ZMod p) _ => (π_in.symm x.1, π_in.symm x.2)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := foldedCommCheck_relabel_invariant π_in π_out f (π_in.symm x.1) (π_in.symm x.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr hx.2
  · intro x₁ _ x₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (π_in.symm.injective h1) (π_in.symm.injective h2)
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨(π_in x.1, π_in x.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (foldedCommCheck_relabel_invariant π_in π_out f x.1 x.2).mp hx.2

/-- Exact `(π_in, π_out)`-invariance of the uniform left-cancellation violation rate. -/
theorem rej_foldedLeftCancelCheck_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedLeftCancelCheck
        (relabelFoldedOp π_in π_out f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedLeftCancelCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij
    (fun (t : ZMod p × ZMod p × ZMod p) _ => (π_in.symm t.1, π_in.symm t.2.1, π_in.symm t.2.2))
    ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := foldedLeftCancelCheck_relabel_invariant π_in π_out f
      (π_in.symm t.1) (π_in.symm t.2.1) (π_in.symm t.2.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr ht.2
  · intro t₁ _ t₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (π_in.symm.injective h1)
      (Prod.ext (π_in.symm.injective h2) (π_in.symm.injective h3))
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨(π_in t.1, π_in t.2.1, π_in t.2.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (foldedLeftCancelCheck_relabel_invariant π_in π_out f t.1 t.2.1 t.2.2).mp ht.2

/-- Exact `(π_in, π_out)`-invariance of the uniform structural violation rate. -/
theorem rej_foldedStructuralCheck_relabelFoldedOp [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (f : ZMod p × ZMod p → ZMod q) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedStructuralCheck
        (relabelFoldedOp π_in π_out f) =
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedStructuralCheck f := by
  rw [rej_uniformOn, rej_uniformOn]
  congr 1
  congr 1
  norm_cast
  refine Finset.card_bij
    (fun (t : ZMod p × ZMod p × ZMod p) _ => (π_in.symm t.1, π_in.symm t.2.1, π_in.symm t.2.2))
    ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := foldedStructuralCheck_relabel_invariant π_in π_out f
      (π_in.symm t.1) (π_in.symm t.2.1) (π_in.symm t.2.2)
    simp only [Equiv.apply_symm_apply] at h
    exact mt h.mpr ht.2
  · intro t₁ _ t₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (π_in.symm.injective h1)
      (Prod.ext (π_in.symm.injective h2) (π_in.symm.injective h3))
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨(π_in t.1, π_in t.2.1, π_in t.2.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact mt (foldedStructuralCheck_relabel_invariant π_in π_out f t.1 t.2.1 t.2.2).mp ht.2

/-- Every target `f ∈ foldedHypothesisClass p q` (for `q < p`) strictly violates left cancellation
with uniform violation probability at least `1 / p³`. -/
theorem groupLawTester_rejects_all_foldedHypothesisClass [NeZero q] (hqp : q < p)
    {f : ZMod p × ZMod p → ZMod q} (hf : f ∈ foldedHypothesisClass p q) :
    (∃ a b₁ b₂ : ZMod p, b₁ ≠ b₂ ∧ f (a, b₁) = f (a, b₂)) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedLeftCancelCheck f := by
  obtain ⟨⟨π_in, π_out⟩, rfl⟩ := hf
  change (∃ a b₁ b₂ : ZMod p,
      b₁ ≠ b₂ ∧ relabelFoldedTarget π_in π_out (a, b₁) = relabelFoldedTarget π_in π_out (a, b₂)) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        foldedLeftCancelCheck (relabelFoldedTarget π_in π_out)
  have hbase := groupLawTester_rejects_foldedModAdd (p := p) (qMod := q) hqp
  obtain ⟨a, b₁, b₂, hne, heq⟩ := hbase.1
  constructor
  · refine ⟨π_in a, π_in b₁, π_in b₂, π_in.injective.ne hne, ?_⟩
    simp [relabelFoldedTarget, heq]
  · rw [← relabelFoldedOp_foldedModAdd π_in π_out, rej_foldedLeftCancelCheck_relabelFoldedOp]
    exact hbase.2.1

end StructuralChecks

end Checks

/-! ## Section 3: Exact prime characterization (`q < p`), completeness & `LocalToGlobal` -/

section PrimeCharacterization

private theorem foldMod_natCast_val {p q : ℕ} [NeZero p] [NeZero q] (hqp : q < p) (y : ZMod q) :
    foldMod p q ((y.val : ℕ) : ZMod p) = y := by
  unfold foldMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt y) hqp), ZMod.natCast_zmod_val]

private theorem rowAgreeCard_foldedModAdd {p q : ℕ} [NeZero p] [NeZero q] (a b : ZMod p) :
    rowAgreeCard (foldedModAdd p q) a b =
      (Finset.univ.filter fun s : ZMod p => foldMod p q (s + (a - b)) = foldMod p q s).card := by
  unfold rowAgreeCard
  refine Finset.card_bij (fun c _ => b + c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum : b + c + (a - b) = a + c := by ring
    rw [hsum]
    exact hc.2
  · intro c₁ _ c₂ _ h
    exact add_left_cancel h
  · intro s hs
    rw [Finset.mem_filter] at hs
    refine ⟨s - b, ?_, by ring⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have ha : a + (s - b) = s + (a - b) := by ring
    have hb : b + (s - b) = s := by ring
    simpa [foldedModAdd, addMod, ha, hb] using hs.2

private theorem foldMod_add_q_eq_iff {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (s : ZMod p) :
    foldMod p q (s + (q : ZMod p)) = foldMod p q s ↔ s.val + q < p := by
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have hq_val : ((q : ZMod p)).val = q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  have hs_lt : s.val < p := ZMod.val_lt s
  by_cases hlt : s.val + q < p
  · constructor
    · intro _; exact hlt
    · intro _
      unfold foldMod
      rw [ZMod.val_add, hq_val, Nat.mod_eq_of_lt hlt, Nat.cast_add, ZMod.natCast_self, add_zero]
  · constructor
    · intro heq
      exfalso
      have hge : p ≤ s.val + q := Nat.le_of_not_lt hlt
      have hval : (s + (q : ZMod p)).val = s.val + q - p := by
        rw [ZMod.val_add, hq_val]
        have h1 : s.val + q = (s.val + q - p) + p := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      unfold foldMod at heq
      rw [hval] at heq
      have hsum : ((s.val + q - p : ℕ) : ZMod q) + (p : ZMod q) = (s.val : ZMod q) := by
        calc ((s.val + q - p : ℕ) : ZMod q) + (p : ZMod q)
            = ((s.val + q - p + p : ℕ) : ZMod q) := by push_cast; rfl
          _ = ((s.val + q : ℕ) : ZMod q) := by rw [Nat.sub_add_cancel hge]
          _ = (s.val : ZMod q) + (q : ZMod q) := by push_cast; rfl
          _ = (s.val : ZMod q) := by rw [ZMod.natCast_self, add_zero]
      rw [heq] at hsum
      have hp0 : (p : ZMod q) = 0 := add_left_cancel (a := (s.val : ZMod q)) (by simpa using hsum)
      exact hndvd ((ZMod.natCast_eq_zero_iff p q).mp hp0)
    · intro hlt'
      exact absurd hlt' hlt

private theorem foldMod_sub_q_eq_iff {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (s : ZMod p) :
    foldMod p q (s - (q : ZMod p)) = foldMod p q s ↔ q ≤ s.val := by
  have hs_lt : s.val < p := ZMod.val_lt s
  have heq : foldMod p q (s - (q : ZMod p)) = foldMod p q s ↔
      foldMod p q ((s - (q : ZMod p)) + (q : ZMod p)) = foldMod p q (s - (q : ZMod p)) := by
    rw [sub_add_cancel, eq_comm]
  rw [heq, foldMod_add_q_eq_iff hp hq hqp (s - (q : ZMod p))]
  by_cases hle : q ≤ s.val
  · have hrep : s - (q : ZMod p) = ((s.val - q : ℕ) : ZMod p) := by
      symm
      apply eq_sub_of_add_eq
      calc ((s.val - q : ℕ) : ZMod p) + (q : ZMod p)
          = ((s.val - q + q : ℕ) : ZMod p) := by push_cast; rfl
        _ = (s.val : ZMod p) := by rw [Nat.sub_add_cancel hle]
        _ = s := ZMod.natCast_zmod_val s
    have hval : (s - (q : ZMod p)).val = s.val - q := by
      rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega
  · have hlt : s.val < q := Nat.lt_of_not_ge hle
    have hrep : s - (q : ZMod p) = ((p + s.val - q : ℕ) : ZMod p) := by
      symm
      apply eq_sub_of_add_eq
      calc ((p + s.val - q : ℕ) : ZMod p) + (q : ZMod p)
          = ((p + s.val - q + q : ℕ) : ZMod p) := by push_cast; rfl
        _ = ((p + s.val : ℕ) : ZMod p) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (p : ZMod p) + (s.val : ZMod p) := by push_cast; rfl
        _ = s := by rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
    have hval : (s - (q : ZMod p)).val = p + s.val - q := by
      rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega

private theorem peakCycle_foldedModAdd_affine {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    {a : ZMod p} {σ : Equiv.Perm (ZMod p)} (hcyc : IsPeakCycle (foldedModAdd p q) a σ) :
    (∀ k : ZMod p, σ k = a + k) ∨ (∀ k : ZMod p, σ k = a - k) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2q : 2 ≤ q := hq.two_le
  have h3p : 3 ≤ p := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hqne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have hle : p ≤ q := Nat.le_of_dvd hq.pos hdvd
    omega
  let δ : ZMod p → ZMod p := fun k => σ (k + (q : ZMod p)) - σ k
  have hδ_pm : ∀ k : ZMod p, δ k = (q : ZMod p) ∨ δ k = -(q : ZMod p) := by
    intro k
    have hcard := hcyc.2 k
    rw [rowAgreeCard_foldedModAdd, card_foldMod_shift_agree_eq_sub_iff p q hp hq hqp] at hcard
    rcases hcard with h1 | h2
    · right
      dsimp only [δ]
      linear_combination -h1
    · left
      dsimp only [δ]
      linear_combination -h2
  have hδ_step : ∀ k : ZMod p, δ (k + (q : ZMod p)) = δ k := by
    intro k
    by_contra hne
    have hneg : δ (k + (q : ZMod p)) = -δ k := by
      rcases hδ_pm k with hk | hk <;> rcases hδ_pm (k + (q : ZMod p)) with hkq | hkq
      · exact absurd (hkq.trans hk.symm) hne
      · rw [hk, hkq]
      · rw [hk, hkq, neg_neg]
      · exact absurd (hkq.trans hk.symm) hne
    have hσeq : σ (k + (q : ZMod p) + (q : ZMod p)) = σ k := by
      have hzero : σ (k + (q : ZMod p) + (q : ZMod p)) - σ k = 0 := by
        calc σ (k + (q : ZMod p) + (q : ZMod p)) - σ k
            = δ (k + (q : ZMod p)) + δ k := by dsimp only [δ]; ring
          _ = -δ k + δ k := by rw [hneg]
          _ = 0 := neg_add_cancel _
      exact sub_eq_zero.mp hzero
    have hkeq : k + (q : ZMod p) + (q : ZMod p) = k := σ.injective hσeq
    have h2q0 : (2 : ZMod p) * (q : ZMod p) = 0 := by
      calc (2 : ZMod p) * (q : ZMod p)
          = (k + (q : ZMod p) + (q : ZMod p)) - k := by ring
        _ = k - k := by rw [hkeq]
        _ = 0 := sub_self k
    exact mul_ne_zero h2ne0 hqne0 h2q0
  let ε : ZMod p := if δ 0 = (q : ZMod p) then 1 else -1
  have hδ0 : δ 0 = ε * (q : ZMod p) := by
    dsimp only [ε]
    split_ifs with hpos
    · rw [hpos, one_mul]
    · rcases hδ_pm 0 with hpos' | hneg
      · exact absurd hpos' hpos
      · rw [hneg, neg_one_mul]
  have hδ_mul : ∀ m : ℕ, δ ((m : ZMod p) * (q : ZMod p)) = δ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : ((m + 1 : ℕ) : ZMod p) * (q : ZMod p) =
          (m : ZMod p) * (q : ZMod p) + (q : ZMod p) := by
        push_cast; ring
      rw [hm, hδ_step, ih]
  have hσ_mul : ∀ m : ℕ,
      σ ((m : ZMod p) * (q : ZMod p)) = a + ε * ((m : ZMod p) * (q : ZMod p)) := by
    intro m
    induction m with
    | zero => simp [hcyc.1]
    | succ m ih =>
      have hm : ((m + 1 : ℕ) : ZMod p) * (q : ZMod p) =
          (m : ZMod p) * (q : ZMod p) + (q : ZMod p) := by
        push_cast; ring
      have hstep : σ ((m : ZMod p) * (q : ZMod p) + (q : ZMod p)) =
          σ ((m : ZMod p) * (q : ZMod p)) + δ ((m : ZMod p) * (q : ZMod p)) := by
        dsimp only [δ]; ring
      rw [hm, hstep, ih, hδ_mul, hδ0]
      ring
  have hσ_aff : ∀ k : ZMod p, σ k = a + ε * k := by
    intro k
    let z : ZMod p := k * (q : ZMod p)⁻¹
    have hz : ((z.val : ℕ) : ZMod p) * (q : ZMod p) = k := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [z]
      rw [mul_assoc, inv_mul_cancel₀ hqne0, mul_one]
    have h1 := hσ_mul z.val
    rwa [hz] at h1
  by_cases hε : δ 0 = (q : ZMod p)
  · left
    intro k
    have hε1 : ε = 1 := by simp [ε, hε]
    rw [hσ_aff k, hε1, one_mul]
  · right
    intro k
    have hεn1 : ε = -1 := by simp [ε, hε]
    rw [hσ_aff k, hεn1]
    ring

private theorem foldedStructuralCheck_foldedModAdd {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (t : ZMod p × ZMod p × ZMod p) :
    foldedStructuralCheck (foldedModAdd p q) t := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have h2q : 2 ≤ q := hq.two_le
  have h3p : 3 ≤ p := by omega
  rcases t with ⟨a, b, c⟩
  refine ⟨foldedModAdd_comm p q a b, ?_, ?_, ?_⟩
  · -- Row histogram check
    unfold foldedRowHistogramCheck
    have hfib : ∀ y : ZMod q,
        rowFiberCard (foldedModAdd p q) a y = p / q + if y.val < p % q then 1 else 0 :=
      fun y => card_foldedModAdd_row_fiber p q a y
    constructor
    · intro y
      rw [hfib y]
      split_ifs
      · right; rfl
      · left; omega
    · have hrem_lt : p % q < q := Nat.mod_lt p hq.pos
      have hset :
          (Finset.univ.filter fun y : ZMod q =>
              rowFiberCard (foldedModAdd p q) a y = p / q + 1) =
            Finset.univ.filter fun y : ZMod q => y.val < p % q := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib y]
        split_ifs with hlt
        · simp [hlt]
        · simp [hlt]
      rw [hset]
      have hcard : (Finset.univ : Finset (Fin (p % q))).card = p % q := by
        rw [Finset.card_univ, Fintype.card_fin]
      refine Eq.trans ?_ hcard
      symm
      refine Finset.card_bij (fun (j : Fin (p % q)) _ => ((j.val : ℕ) : ZMod q)) ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans j.isLt hrem_lt)]
        exact j.isLt
      · intro j₁ _ j₂ _ heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (lt_trans j₁.isLt hrem_lt),
          Nat.mod_eq_of_lt (lt_trans j₂.isLt hrem_lt)] at hv
        exact Fin.ext hv
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨⟨y.val, hy.2⟩, Finset.mem_univ _, ZMod.natCast_zmod_val y⟩
  · -- Seam balance check (row distinctness + peak-overlap degree 2)
    unfold foldedSeamBalanceCheck
    constructor
    · intro hab
      rw [rowAgreeCard_foldedModAdd, card_foldMod_shift_agree p q hndvd (a - b)]
      have hd0 : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hd_pos : 0 < (a - b).val :=
        Nat.pos_of_ne_zero fun h0 => hd0 ((ZMod.val_eq_zero _).mp h0)
      have hd_lt : (a - b).val < p := ZMod.val_lt _
      simp only [hd0, ↓reduceIte]
      split_ifs <;> omega
    · have h2ne0 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
        have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      have hqne0 : (q : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
        have hle : p ≤ q := Nat.le_of_dvd hq.pos hdvd
        omega
      have hne_pair : a - (q : ZMod p) ≠ a + (q : ZMod p) := by
        intro heq
        have h2q0 : (2 : ZMod p) * (q : ZMod p) = 0 := by
          calc (2 : ZMod p) * (q : ZMod p)
              = (a + (q : ZMod p)) - (a - (q : ZMod p)) := by ring
            _ = 0 := by rw [heq, sub_self]
        exact mul_ne_zero h2ne0 hqne0 h2q0
      have hset :
          (Finset.univ.filter fun u : ZMod p => rowAgreeCard (foldedModAdd p q) a u = p - q) =
            {a - (q : ZMod p), a + (q : ZMod p)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, rowAgreeCard_foldedModAdd,
          card_foldMod_shift_agree_eq_sub_iff p q hp hq hqp]
        constructor
        · rintro (h1 | h2)
          · left; linear_combination -h1
          · right; linear_combination -h2
        · rintro (rfl | rfl)
          · left; ring
          · right; ring
      rw [hset, Finset.card_pair hne_pair]
  · -- Canonical latent cyclic-group + folding factorization check
    unfold foldedFactorCheck
    constructor
    · -- Existence: shift cycle `σ k = a + k` with seam anchor `s₀ = -2 * a`.
      let σ : Equiv.Perm (ZMod p) := Equiv.addLeft a
      let s₀ : ZMod p := -(2 : ZMod p) * a
      refine ⟨σ, s₀, ?_, ?_, ?_⟩
      · refine ⟨by simp [σ], fun k => ?_⟩
        rw [rowAgreeCard_foldedModAdd, card_foldMod_shift_agree_eq_sub_iff p q hp hq hqp]
        right
        simp only [σ, Equiv.coe_addLeft]
        ring
      · unfold IsSeamAnchor
        have hsum0 : σ 0 + σ s₀ = 0 := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        have hsum0q : σ 0 + σ (s₀ + (q : ZMod p)) = (q : ZMod p) := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        have hsum1 : σ 0 + σ (s₀ - 1) = -1 := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        have hsum1q : σ 0 + σ (s₀ - 1 + (q : ZMod p)) = -1 + (q : ZMod p) := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        constructor
        · change foldMod p q (σ 0 + σ s₀) = foldMod p q (σ 0 + σ (s₀ + (q : ZMod p)))
          rw [hsum0, hsum0q]
          have h := (foldMod_add_q_eq_iff hp hq hqp 0).mpr (by rw [ZMod.val_zero, zero_add]; exact hqp)
          simpa using h.symm
        · change foldMod p q (σ 0 + σ (s₀ - 1)) ≠
            foldMod p q (σ 0 + σ (s₀ - 1 + (q : ZMod p)))
          rw [hsum1, hsum1q]
          intro heq
          have hlt := (foldMod_add_q_eq_iff hp hq hqp (-1)).mp heq.symm
          have hrep : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
            have h0 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
              calc ((p - 1 : ℕ) : ZMod p) + 1
                  = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; rfl
                _ = (p : ZMod p) := by rw [Nat.sub_add_cancel (by omega)]
                _ = 0 := ZMod.natCast_self p
            exact (eq_neg_of_add_eq_zero_left h0).symm
          have hval : (-1 : ZMod p).val = p - 1 := by
            rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hval] at hlt
          omega
      · intro y₁ y₂ heq
        have heval : ∀ y : ZMod q,
            foldedModAdd p q (σ 0, σ (s₀ + (y.val : ZMod p))) = y := by
          intro y
          have hsum : σ 0 + σ (s₀ + (y.val : ZMod p)) = ((y.val : ℕ) : ZMod p) := by
            simp only [σ, s₀, Equiv.coe_addLeft]
            ring
          change foldMod p q (σ 0 + σ (s₀ + (y.val : ZMod p))) = y
          rw [hsum, foldMod_natCast_val hqp y]
        dsimp only at heq
        rwa [heval y₁, heval y₂] at heq
    · -- Universal consistency across every valid `(σ, s₀)` at `a`.
      intro σ s₀ hcyc hseam
      rcases peakCycle_foldedModAdd_affine hp hq hqp hcyc with hpos | hneg
      · -- Orientation `ε = +1`: `σ k = a + k`, `2 * a + s₀ = 0`.
        set u : ZMod p := (2 : ZMod p) * a + s₀
        have hu_in : u.val + q < p := by
          have h1 : foldMod p q (u + (q : ZMod p)) = foldMod p q u := by
            have hs1 := hseam.1
            change foldMod p q (σ 0 + σ s₀) = foldMod p q (σ 0 + σ (s₀ + (q : ZMod p))) at hs1
            rw [hpos 0, hpos s₀, hpos (s₀ + (q : ZMod p))] at hs1
            have ha1 : a + 0 + (a + s₀) = u := by dsimp only [u]; ring
            have ha2 : a + 0 + (a + (s₀ + (q : ZMod p))) = u + (q : ZMod p) := by
              dsimp only [u]; ring
            rw [ha1, ha2] at hs1
            exact hs1.symm
          exact (foldMod_add_q_eq_iff hp hq hqp u).mp h1
        have hu_prev : ¬ ((u - 1).val + q < p) := by
          intro hlt
          have h1 := (foldMod_add_q_eq_iff hp hq hqp (u - 1)).mpr hlt
          apply hseam.2
          change foldMod p q (σ 0 + σ (s₀ - 1)) =
            foldMod p q (σ 0 + σ (s₀ - 1 + (q : ZMod p)))
          rw [hpos 0, hpos (s₀ - 1), hpos (s₀ - 1 + (q : ZMod p))]
          have ha1 : a + 0 + (a + (s₀ - 1)) = u - 1 := by dsimp only [u]; ring
          have ha2 : a + 0 + (a + (s₀ - 1 + (q : ZMod p))) = u - 1 + (q : ZMod p) := by
            dsimp only [u]; ring
          rw [ha1, ha2]
          exact h1.symm
        have hu0 : u = 0 := by
          by_contra hne
          have hpos_val : 1 ≤ u.val :=
            Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero u).mp h0)
          have hrep : u - 1 = ((u.val - 1 : ℕ) : ZMod p) := by
            symm
            apply eq_sub_of_add_eq
            calc ((u.val - 1 : ℕ) : ZMod p) + 1
                = ((u.val - 1 + 1 : ℕ) : ZMod p) := by push_cast; rfl
              _ = (u.val : ZMod p) := by rw [Nat.sub_add_cancel hpos_val]
              _ = u := ZMod.natCast_zmod_val u
          have hval : (u - 1).val = u.val - 1 := by
            rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt u; omega)]
          rw [hval] at hu_prev
          omega
        have hsymm : ∀ x : ZMod p, σ.symm x = x - a := by
          intro x
          apply σ.injective
          rw [σ.apply_symm_apply, hpos (x - a)]
          ring
        have harg : σ.symm b + σ.symm c - s₀ = b + c := by
          rw [hsymm b, hsymm c]
          linear_combination -hu0
        have hrhs_arg :
            σ 0 + σ (s₀ + ((foldMod p q (σ.symm b + σ.symm c - s₀)).val : ZMod p)) =
              ((foldMod p q (b + c)).val : ZMod p) := by
          rw [hpos 0, hpos _, harg]
          linear_combination hu0
        change foldMod p q (b + c) =
          foldMod p q (σ 0 + σ (s₀ + ((foldMod p q (σ.symm b + σ.symm c - s₀)).val : ZMod p)))
        rw [hrhs_arg, foldMod_natCast_val hqp]
      · -- Orientation `ε = -1`: `σ k = a - k`, `2 * a - s₀ = -1`.
        set u : ZMod p := (2 : ZMod p) * a - s₀
        have hu_in : q ≤ u.val := by
          have h1 : foldMod p q (u - (q : ZMod p)) = foldMod p q u := by
            have hs1 := hseam.1
            change foldMod p q (σ 0 + σ s₀) = foldMod p q (σ 0 + σ (s₀ + (q : ZMod p))) at hs1
            rw [hneg 0, hneg s₀, hneg (s₀ + (q : ZMod p))] at hs1
            have ha1 : a - 0 + (a - s₀) = u := by dsimp only [u]; ring
            have ha2 : a - 0 + (a - (s₀ + (q : ZMod p))) = u - (q : ZMod p) := by
              dsimp only [u]; ring
            rw [ha1, ha2] at hs1
            exact hs1.symm
          exact (foldMod_sub_q_eq_iff hp hq hqp u).mp h1
        have hu_next : ¬ (q ≤ (u + 1).val) := by
          intro hge
          have h1 := (foldMod_sub_q_eq_iff hp hq hqp (u + 1)).mpr hge
          apply hseam.2
          change foldMod p q (σ 0 + σ (s₀ - 1)) =
            foldMod p q (σ 0 + σ (s₀ - 1 + (q : ZMod p)))
          rw [hneg 0, hneg (s₀ - 1), hneg (s₀ - 1 + (q : ZMod p))]
          have ha1 : a - 0 + (a - (s₀ - 1)) = u + 1 := by dsimp only [u]; ring
          have ha2 : a - 0 + (a - (s₀ - 1 + (q : ZMod p))) = u + 1 - (q : ZMod p) := by
            dsimp only [u]; ring
          rw [ha1, ha2]
          exact h1.symm
        have hu_neg1 : u = -1 := by
          have hu_lt : u.val < p := ZMod.val_lt u
          have hu_val : u.val = p - 1 := by
            by_contra hne
            have hlt1 : u.val + 1 < p := by omega
            have hval1 : (u + 1).val = u.val + 1 := by
              rw [ZMod.val_add]
              have h1val : (1 : ZMod p).val = 1 := by
                have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
                rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              rw [h1val, Nat.mod_eq_of_lt hlt1]
            rw [hval1] at hu_next
            omega
          have h0 : u + 1 = 0 := by
            calc u + 1 = ((u.val : ℕ) : ZMod p) + 1 := by rw [ZMod.natCast_zmod_val]
              _ = ((p - 1 : ℕ) : ZMod p) + 1 := by rw [hu_val]
              _ = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; rfl
              _ = (p : ZMod p) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 0 := ZMod.natCast_self p
          exact eq_neg_of_add_eq_zero_left h0
        have hsymm : ∀ x : ZMod p, σ.symm x = a - x := by
          intro x
          apply σ.injective
          rw [σ.apply_symm_apply, hneg (a - x)]
          ring
        have harg : σ.symm b + σ.symm c - s₀ = -1 - (b + c) := by
          rw [hsymm b, hsymm c]
          linear_combination hu_neg1
        have hrhs_arg :
            σ 0 + σ (s₀ + ((foldMod p q (σ.symm b + σ.symm c - s₀)).val : ZMod p)) =
              -1 - ((foldMod p q (-1 - (b + c))).val : ZMod p) := by
          rw [hneg 0, hneg _, harg]
          linear_combination hu_neg1
        change foldMod p q (b + c) =
          foldMod p q (σ 0 + σ (s₀ + ((foldMod p q (σ.symm b + σ.symm c - s₀)).val : ZMod p)))
        rw [hrhs_arg, foldMod_neg_one_sub, foldMod_natCast_val hqp, foldMod_neg_one_sub]
        have hinv : seamFlipOut p q (seamFlipOut p q (foldMod p q (b + c))) =
            foldMod p q (b + c) := by
          have h1 := congrArg (fun τ : Equiv.Perm (ZMod q) => τ (foldMod p q (b + c)))
            (seamFlipOut_mul_self p q)
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1
          exact h1
        exact hinv.symm

/-- **Exact deterministic completeness for all `(π_in, π_out)` (`M3-A2`):** for primes `q < p`,
every `relabelFoldedTarget π_in π_out` passes `foldedStructuralCheck` on every triple with zero
violation rate and is accepted on every query sequence for any threshold `τ ≥ 0`. -/
theorem foldedStructuralCheck_sound_for_all_perm {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (∀ t : ZMod p × ZMod p × ZMod p,
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) t) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) = 0 ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ (m : ℕ) (qs : Fin m → ZMod p × ZMod p × ZMod p),
      Accepts foldedStructuralCheck (relabelFoldedTarget π_in π_out) τ qs) := by
  have hall : ∀ t : ZMod p × ZMod p × ZMod p,
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) t := by
    rintro ⟨a, b, c⟩
    rw [← relabelFoldedOp_foldedModAdd π_in π_out]
    have h := foldedStructuralCheck_relabel_invariant π_in π_out (foldedModAdd p q)
      (π_in.symm a) (π_in.symm b) (π_in.symm c)
    simp only [Equiv.apply_symm_apply] at h
    exact h.mpr (foldedStructuralCheck_foldedModAdd hp hq hqp _)
  exact ⟨hall, rej_eq_zero_of_forall hall, fun τ hτ _ qs => accepts_of_forall hτ hall qs⟩

/-- **Perfect completeness of the full-table Task-2 structural verifier (`foldedStructuralCheck`):**
for primes `q < p`, every `f ∈ foldedHypothesisClass p q` has exact violation rate `0` and is
rejected with probability `0` on `m` IID uniform triple indices for every threshold `τ ≥ 0`.
(Note: `foldedStructuralCheck` is a full-table `(π_in, π_out)`-invariant structural verifier using
`p²` queries & `O(p!)` permutation search per check, NOT an `O(1)`-query local property tester.) -/
theorem foldedModTester_complete {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    {f : ZMod p × ZMod p → ZMod q} (hf : f ∈ foldedHypothesisClass p q)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedStructuralCheck f = 0 ∧
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | ¬ Accepts foldedStructuralCheck f τ qs} = 0 := by
  obtain ⟨⟨π_in, π_out⟩, rfl⟩ := hf
  have hrej := (foldedStructuralCheck_sound_for_all_perm hp hq hqp π_in π_out).2.1
  exact ⟨hrej, reject_eq_zero hrej hτ m⟩

/-- **Exact prime characterization of `foldedHypothesisClass p q` (`M3-A2`):** for primes `q < p`,
a binary table `f : ZMod p × ZMod p → ZMod q` belongs to `foldedHypothesisClass p q` if and only
if it passes the full-table `(π_in, π_out)`-invariant structural verifier `foldedStructuralCheck`
on every triple `(a, b, c)`. -/
theorem mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck
    {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (f : ZMod p × ZMod p → ZMod q) :
    f ∈ foldedHypothesisClass p q ↔
      ∀ t : ZMod p × ZMod p × ZMod p, foldedStructuralCheck f t := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · rintro ⟨⟨π_in, π_out⟩, rfl⟩
    exact (foldedStructuralCheck_sound_for_all_perm hp hq hqp π_in π_out).1
  · intro hall
    obtain ⟨σ, s₀, hcyc, hseam, hdec⟩ := (hall (0, 0, 0)).2.2.2.1
    have h2q : 2 ≤ q := hq.two_le
    have h3p : 3 ≤ p := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    let h : ZMod p := s₀ * (2 : ZMod p)⁻¹
    have h2h : h + h = s₀ := by
      dsimp only [h]
      calc s₀ * (2 : ZMod p)⁻¹ + s₀ * (2 : ZMod p)⁻¹
          = s₀ * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
        _ = s₀ * 1 := by rw [mul_inv_cancel₀ h2ne0]
        _ = s₀ := mul_one s₀
    let π_in : Equiv.Perm (ZMod p) := (Equiv.addRight h).trans σ
    let π_out : Equiv.Perm (ZMod q) :=
      Equiv.ofBijective (fun y : ZMod q => f (σ 0, σ (s₀ + (y.val : ZMod p))))
        ((Finite.injective_iff_bijective).mp hdec)
    refine ⟨(π_in, π_out), funext fun x => ?_⟩
    rcases x with ⟨b, c⟩
    have hpred := (hall (0, b, c)).2.2.2.2 σ s₀ hcyc hseam
    have hsymm : ∀ z : ZMod p, π_in.symm z = σ.symm z - h := by
      intro z
      simp [π_in, sub_eq_add_neg]
    have hsum : π_in.symm b + π_in.symm c = σ.symm b + σ.symm c - s₀ := by
      rw [hsymm b, hsymm c]
      linear_combination -h2h
    change π_out (foldMod p q (π_in.symm b + π_in.symm c)) = f (b, c)
    rw [hsum]
    exact hpred.symm

/-- **Counting `LocalToGlobal` inequality (`c = p³`) for the full-table Task-2 structural
verifier (`M3-A2`):** for primes `q < p`, `foldedStructuralCheck` satisfies `LocalToGlobal` for
`foldedHypothesisClass p q` with counting constant `p ^ 3`. Note: `foldedStructuralCheck` is a
full-table `(π_in, π_out)`-invariant structural verifier (`p²` queries & `O(p!)` permutation search
per check; counting `LocalToGlobal` constant `p³`), NOT an `O(1)`-query local property tester.
Contrast with `foldedCommCheck_localToGlobal_half` below (and `GroupLawTester.locate_comm_sharp`),
which IS a genuine 2-query local tester with dimension-free constant `1/2` and
`O(1/ε² log(1/δ))` query complexity. -/
theorem foldedModTester_localToGlobal {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      foldedStructuralCheck (foldedHypothesisClass p q) ((p ^ 3 : ℕ) : ℝ≥0∞) := by
  intro f
  by_cases hf : f ∈ foldedHypothesisClass p q
  · rw [distToSet_of_mem hf]
    exact zero_le
  · have hnotall : ¬ ∀ t : ZMod p × ZMod p × ZMod p, foldedStructuralCheck f t := by
      intro hall
      exact hf ((mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck hp hq hqp f).mpr hall)
    push Not at hnotall
    obtain ⟨t₀, ht₀⟩ := hnotall
    have hcard_pos : 1 ≤ (Finset.univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ¬ foldedStructuralCheck f t)).card :=
      Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
    have hcard_univ : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
      ring
    have hp3_pos : (0 : ℝ) < ((p ^ 3 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos hp.pos 3)
    have hrej_ge : (1 : ℝ≥0∞) ≤ ((p ^ 3 : ℕ) : ℝ≥0∞) *
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedStructuralCheck f := by
      rw [rej_uniformOn, hcard_univ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hge1 : (1 : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) *
          (((Finset.univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
              ¬ foldedStructuralCheck f t)).card : ℝ) / ((p ^ 3 : ℕ) : ℝ)) := by
        rw [mul_div_cancel₀ _ hp3_pos.ne']
        exact_mod_cast hcard_pos
      simpa using ENNReal.ofReal_le_ofReal hge1
    have hdist_le1 : distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedHypothesisClass p q) ≤ 1 := by
      refine (distToSet_le (g := foldedModAdd p q)
        (show foldedModAdd p q ∈ foldedHypothesisClass p q from
          ⟨(1, 1), relabelFoldedTarget_one p q⟩)).trans ?_
      exact taskDist_le_one f (foldedModAdd p q)
    exact hdist_le1.trans hrej_ge

/-! ### Dimension-free (`c = 1/2`) `LocalToGlobal` for `foldedCommCheck` -/

/-- The set of all commutative maps `ZMod p × ZMod p → ZMod q`. -/
def foldedSymmetricClass (p q : ℕ) : Set (ZMod p × ZMod p → ZMod q) :=
  {g | ∀ a b : ZMod p, g (a, b) = g (b, a)}

theorem foldedHypothesisClass_subset_foldedSymmetricClass {p qMod : ℕ} [NeZero p] [NeZero qMod] :
    foldedHypothesisClass p qMod ⊆ foldedSymmetricClass p qMod := by
  rintro f ⟨⟨π_in, π_out⟩, rfl⟩ a b
  exact relabelFoldedTarget_comm p qMod π_in π_out a b

/-- **Tight dimension-free `LocalToGlobal` for the genuine 2-query local tester `foldedCommCheck`
(constant `1/2`, independent of `p, qMod`):** symmetrizing along `a.val ≤ b.val` achieves
`distToSet (uniformOn Set.univ) f (foldedSymmetricClass p qMod) ≤ (1 / 2) * rej ... foldedCommCheck f`,
yielding a genuine 2-query local tester with `O(1/ε² log(1/δ))` query complexity (parallel to
`GroupLawTester.locate_comm_sharp`, and in sharp contrast to the full-table verifier
`foldedStructuralCheck` above). -/
theorem foldedCommCheck_localToGlobal_half {p qMod : ℕ} [NeZero p] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      foldedCommCheck (foldedSymmetricClass p qMod) (ENNReal.ofReal (1 / 2)) := by
  classical
  refine localToGlobal_of_counting (c := (1 / 2 : ℝ)) (by norm_num) fun f => ?_
  let g : ZMod p × ZMod p → ZMod qMod :=
    fun x => if x.1.val ≤ x.2.val then f (x.1, x.2) else f (x.2, x.1)
  have hg : g ∈ foldedSymmetricClass p qMod := by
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
  let V : Finset (ZMod p × ZMod p) := Finset.univ.filter fun x => ¬ foldedCommCheck f x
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
    simpa [g, hnotle, foldedCommCheck] using hcomm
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

end PrimeCharacterization

/-! ## Section 4: Hoeffding localization (`locate`) & quantitative `NearTransfer` -/

section HoeffdingBridge

/-- **Dimension-free Hoeffding localization for the genuine 2-query local commutativity tester
`foldedCommCheck` (`M3-A2`):** on `m` IID uniform pair queries (2 oracle evaluations per query),
accepting `foldedCommCheck` at threshold `τ` while `f` is farther than `(1 / 2) * (τ + t)` from
`foldedSymmetricClass p q` has probability at most `exp (-2 * m * t²)` — independent of `p, q`,
giving `O(1/ε² log(1/δ))` query complexity (matching `GroupLawTester.locate_comm_sharp`). Contrast
with the full-table structural verifier `locate_foldedMod_prime` below. -/
theorem locate_foldedMod_comm {p qMod : ℕ} [NeZero p]
    (f : ZMod p × ZMod p → ZMod qMod) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) m
        {qs | Accepts foldedCommCheck f τ qs ∧
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              (foldedSymmetricClass p qMod)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p))) (τ := τ)
    foldedCommCheck_localToGlobal_half (f := f) (Set.toFinite _).measurableSet ht m

/-- **Hoeffding soundness for the full-table Task-2 structural verifier (`foldedStructuralCheck`):**
if the true structural violation rate is at least `τ + t` (`t ≥ 0`), acceptance probability on `m`
IID uniform triple indices is at most `exp (-2 * m * t²)`. (Note: each check reads all `p²` table
entries and performs `O(p!)` permutation search over `Equiv.Perm (ZMod p)`, so this is a
full-table structural verifier, NOT an `O(1)`-query local property tester.) -/
theorem foldedModTester_sound {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (f : ZMod p × ZMod p → ZMod qMod) {τ t : ℝ} (ht : 0 ≤ t)
    (hrej : τ + t ≤
      (rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        foldedStructuralCheck f).toReal)
    (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts foldedStructuralCheck f τ qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  accept_le (Set.toFinite _).measurableSet ht hrej m

/-- **Bridge `locate` theorem for Task 2 (`foldedHypothesisClass p q`, primes `q < p`) via the
full-table `(π_in, π_out)`-invariant structural verifier `foldedStructuralCheck`:** the probability
over `m` IID uniform triple indices that `foldedStructuralCheck` accepts while `f` is farther than
`p³ * (τ + t)` from `foldedHypothesisClass p q` is at most `exp (-2 * m * t²)`.
**Complexity honesty:** `foldedStructuralCheck` / `locate_foldedMod_prime` is a **full-table
`(π_in, π_out)`-invariant structural verifier (`p²` queries & `O(p!)` permutation search per check;
counting `LocalToGlobal` constant `p³`), NOT an `O(1)`-query local property tester** — contrast
with `locate_foldedMod_comm` (and `GroupLawTester.locate_comm_sharp`), which IS a genuine **2-query
local tester with dimension-free constant `1/2` and `O(1/ε² log(1/δ))` query complexity**. -/
theorem locate_foldedMod_prime {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (f : ZMod p × ZMod p → ZMod q) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts foldedStructuralCheck f τ qs ∧
          ((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              (foldedHypothesisClass p q)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    (foldedModTester_localToGlobal hp hq hqp) (f := f) (Set.toFinite _).measurableSet ht m

/-- **Setting-level `Near` localization for Task 2 (`foldedHypothesisClass p q`, primes `q < p`)
via the full-table structural verifier `foldedStructuralCheck`:** outside an event of probability
at most `exp (-2 * m * t²)`, acceptance places every uniform noiseless setting with target `f` in
`Near (p³ * (τ + t)) (foldedHypothesisClass p q)`. (Full-table `(π_in, π_out)`-invariant structural
verifier: `p²` queries & `O(p!)` permutation search per check; counting `LocalToGlobal` constant
`p³`; NOT an `O(1)`-query local property tester.) -/
theorem locate_foldedMod_near_prime {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    (f : ZMod p × ZMod p → ZMod q) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts foldedStructuralCheck f τ qs ∧
          ∃ s : Setting (ZMod p × ZMod p) (ZMod q) O Θ U n,
            Population.Uniform s.population ∧ Task.Deterministic s.task f ∧
            s ∉ Near (((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t))
              (foldedHypothesisClass p q)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_near (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    (foldedModTester_localToGlobal hp hq hqp) (f := f) (Set.toFinite _).measurableSet ht m

/-- **Quantitative `NearTransfer` for Task 2 (`Holds.near`):** lifts any exact-region
fixed-parameter risk bound `b` on `foldedHypothesisClass p q` to `b + B * ε.toReal` on
`Near ε (foldedHypothesisClass p q)` under `RiskRegular B θ`. Note: when `ε = p³ * (τ + t)` is
supplied by `locate_foldedMod_prime` / `locate_foldedMod_near_prime`, that localization uses the
full-table `(π_in, π_out)`-invariant structural verifier (`p²` queries & `O(p!)` permutation search
per check; counting `LocalToGlobal` constant `p³`), NOT an `O(1)`-query local property tester. -/
theorem foldedMod_near_risk_transfer {p q : ℕ} [NeZero p] [NeZero q]
    {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (Near ε (foldedHypothesisClass p q) ∩ RiskRegular B θ ∩
      RetaskBound (foldedHypothesisClass p q) θ b :
      Region (ZMod p × ZMod p) (ZMod q) O Θ U n)
      fun s => s.risk θ ≤ b + B * ε.toReal :=
  Holds.near (fun _ _ => measurable_of_countable _) hB0 hε

/-- Setting-level form of `foldedMod_near_risk_transfer`. -/
theorem foldedMod_risk_le_of_near {p q : ℕ} [NeZero p] [NeZero q]
    {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    {s : Setting (ZMod p × ZMod p) (ZMod q) O Θ U n}
    (hs : s ∈ Near ε (foldedHypothesisClass p q))
    (hreg : s ∈ RiskRegular B θ)
    (h : s ∈ RetaskBound (foldedHypothesisClass p q) θ b) :
    s.risk θ ≤ b + B * ε.toReal :=
  foldedMod_near_risk_transfer hB0 hε s ⟨⟨hs, hreg⟩, h⟩

end HoeffdingBridge

/-! ## Section 5: White-box checkability & sample-access impossibility boundaries -/

section Boundaries

/-- Family of single-example data laws generated by `foldedModAddSetting p q π_in π_out n` across
all input/output token relabellings `(π_in, π_out)`. -/
def foldedSettingDataLaws (p q : ℕ) [NeZero p] [NeZero q] (n : ℕ) :
    Set (Measure ((ZMod p × ZMod p) × ZMod q)) :=
  {ρ | ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
    ρ = (foldedModAddSetting p q π_in π_out n).law}

theorem isProbabilityMeasure_foldedModAddSetting_law (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    IsProbabilityMeasure (foldedModAddSetting p q π_in π_out n).law := by
  change IsProbabilityMeasure
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask π_in π_out)
  infer_instance

/-- **White-box checkability for a two-stage sequentially composed grammar architecture,
TorchLean optimizer step, and Task-2 loss (`ε = 0, δ = 0`):** decidable syntactic checks on the
composed term `Arch.seq t₁ t₂` certify exact `DepthLE`, `WidthLE`, additive parameter count
`numParams (ps₁ ++ ps₂) ≤ B₁ + B₂`, TorchLean SGD update alignment, and `Objective.Bounded01` on
`foldedModAddSetting`. -/
theorem foldedMod_composed_arch_whitebox_checkable
    {p q n : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {Θ : Type*} {ps₁ ps₂ : List TorchLean.Shape} {σ τ ρ s : TorchLean.Shape}
    (t₁ : OpenTheory.Grammar.Arch ps₁ [σ] [τ])
    (t₂ : OpenTheory.Grammar.Arch ps₂ [τ] [ρ])
    (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ ρ)
    (harch : Architecture.ArchitectureIs (OpenTheory.Grammar.Arch.seq t₁ t₂) model)
    (k w B₁ B₂ : ℕ)
    (hchk :
      (decide ((OpenTheory.Grammar.Arch.seq t₁ t₂).depth ≤ k) &&
       decide (t₁.width ≤ w) &&
       decide (t₂.width ≤ w) &&
       decide (OpenTheory.Grammar.Arch.numParams ps₁ ≤ B₁) &&
       decide (OpenTheory.Grammar.Arch.numParams ps₂ ≤ B₂)) = true)
    (state : Optim.SGD.State ℝ s)
    (parameters gradients : TorchLean.Tensor ℝ s) :
    Architecture.DepthLE k (OpenTheory.Grammar.Arch.seq t₁ t₂) model ∧
    Architecture.WidthLE w (OpenTheory.Grammar.Arch.seq t₁ t₂) model ∧
    OpenTheory.Grammar.Arch.numParams (ps₁ ++ ps₂) ≤ B₁ + B₂ ∧
    (Optim.SGD.update state parameters gradients).parameters =
      Optim.GD.step state.learningRate (fun _ => gradients) parameters ∧
    Objective.Bounded01 (foldedModAddSetting p q π_in π_out n).loss := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hdep, hw1⟩, hw2⟩, hb1⟩, hb2⟩
  refine ⟨⟨harch, hdep⟩, ⟨harch, ?_⟩, ?_, ?_, foldedModAddSetting_bounded01 p q π_in π_out n⟩
  · rw [OpenTheory.Grammar.Arch.width_seq]
    exact max_le hw1 hw2
  · rw [OpenTheory.Grammar.Arch.numParams_append]
    exact Nat.add_le_add hb1 hb2
  · exact OpenTheory.Optimizer.sgd_eq_step state parameters gradients

/-- **Sample-access impossibility (`provablyUntestable`) for `IID` vs `MixtureOfIID` on Task 2:**
on `foldedModAddSetting`, any measurable `[0, 1]`-valued dataset test `φ` whose rejection rate is
at most `α` under every IID folded-modular-addition law also has rejection rate at most `α` under
every mixture of those IID laws (`Bridge.Limits.mixtureOfIID_undetectable'`). -/
theorem foldedMod_iid_vs_mixture_untestable
    {p q n : ℕ} [NeZero p] [NeZero q]
    {M : Measure (Measure ((ZMod p × ZMod p) × ZMod q))} [IsProbabilityMeasure M]
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ foldedSettingDataLaws p q n)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ≥0∞}
    (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      (∫⁻ d, φ d ∂sampleLaw (foldedModAddSetting p q π_in π_out n).law n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α := by
  have hM' : ∀ᵐ ρ ∂M, ρ ∈ foldedSettingDataLaws p q n ∧ IsProbabilityMeasure ρ :=
    hM.mono fun ρ hρ => by
      rcases hρ with ⟨π_in, π_out, rfl⟩
      exact ⟨⟨π_in, π_out, rfl⟩, isProbabilityMeasure_foldedModAddSetting_law p q π_in π_out n⟩
  refine Bridge.Limits.mixtureOfIID_undetectable' hM' hS hφ hφ_one ?_
  rintro ρ ⟨π_in, π_out, rfl⟩ _
  exact hLevel π_in π_out

/-- **Combined white-box checkable & sample-access untestable boundaries for Task 2 (`M3-A2`):**
pairs exact zero-error white-box certification of sequentially composed `Models.Grammar.Arch`
budgets, TorchLean SGD updates, and Task-2 `Bounded01` loss with the sample-access impossibility
of separating `Sampling.IID` from `Sampling.MixtureOfIID` on `foldedModAddSetting`. -/
theorem foldedMod_whitebox_and_untestable_boundaries
    {p q n : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {Θ : Type*} {ps₁ ps₂ : List TorchLean.Shape} {σ τ ρ s : TorchLean.Shape}
    (t₁ : OpenTheory.Grammar.Arch ps₁ [σ] [τ])
    (t₂ : OpenTheory.Grammar.Arch ps₂ [τ] [ρ])
    (model : Θ → TorchLean.Tensor ℝ σ → TorchLean.Tensor ℝ ρ)
    (harch : Architecture.ArchitectureIs (OpenTheory.Grammar.Arch.seq t₁ t₂) model)
    (k w B₁ B₂ : ℕ)
    (hchk :
      (decide ((OpenTheory.Grammar.Arch.seq t₁ t₂).depth ≤ k) &&
       decide (t₁.width ≤ w) &&
       decide (t₂.width ≤ w) &&
       decide (OpenTheory.Grammar.Arch.numParams ps₁ ≤ B₁) &&
       decide (OpenTheory.Grammar.Arch.numParams ps₂ ≤ B₂)) = true)
    (state : Optim.SGD.State ℝ s)
    (parameters gradients : TorchLean.Tensor ℝ s)
    {M : Measure (Measure ((ZMod p × ZMod p) × ZMod q))} [IsProbabilityMeasure M]
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hM : ∀ᵐ μ ∂M, μ ∈ foldedSettingDataLaws p q n)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ≥0∞}
    (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ (σ_in : Equiv.Perm (ZMod p)) (σ_out : Equiv.Perm (ZMod q)),
      (∫⁻ d, φ d ∂sampleLaw (foldedModAddSetting p q σ_in σ_out n).law n) ≤ α) :
    (Architecture.DepthLE k (OpenTheory.Grammar.Arch.seq t₁ t₂) model ∧
     Architecture.WidthLE w (OpenTheory.Grammar.Arch.seq t₁ t₂) model ∧
     OpenTheory.Grammar.Arch.numParams (ps₁ ++ ps₂) ≤ B₁ + B₂ ∧
     (Optim.SGD.update state parameters gradients).parameters =
       Optim.GD.step state.learningRate (fun _ => gradients) parameters ∧
     Objective.Bounded01 (foldedModAddSetting p q π_in π_out n).loss) ∧
    (∫⁻ d, φ d ∂S) ≤ α :=
  ⟨foldedMod_composed_arch_whitebox_checkable π_in π_out t₁ t₂ model harch k w B₁ B₂ hchk
      state parameters gradients,
   foldedMod_iid_vs_mixture_untestable hM hS hφ hφ_one hLevel⟩

end Boundaries

end OpenTheory.Bridge.Generative.FoldedModTester
