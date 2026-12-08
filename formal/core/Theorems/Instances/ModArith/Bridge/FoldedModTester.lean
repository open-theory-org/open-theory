import Assumptions.Instances.ModArith
import Theorems.Bridge.WhiteBox
import Theorems.Bridge.Basic
import Theorems.Bridge.Tester
import Theorems.Bridge.Transfer
import Theorems.Bridge.Impossibility
import Theorems.Bridge.EndToEndChain
import Theorems.Instances.ModArith.Bridge.GroupLawTester
import Foundations.Optimization.Optimizers
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Objects.Architecture.Syntax
import Objects.Architecture.Features
import Objects.Objective.LossAtom
import Objects.Optimizer.Spec
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Assumptions.Learner.Optimizer
import Problems.BridgeContract
import Problems.Dominance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-! # Compositional `(π_in, π_out)`-Invariant Structural Verifier, Local Tester & Bridge Boundaries for Folded Modular Addition (`Theorems/Instances/ModArith/Bridge/FoldedModTester.lean`)

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.Bridge.FoldedModTester`) upgrades legacy
`Bridge/Instances/ModArith/FoldedModTester.lean` directly onto the Stage 2/3 spine with ZERO legacy
imports (dropping legacy `Bridge/Generative/Rules`, `Assumptions/Instances/FoldedModularAddition`,
and legacy `Bridge.*` / `Assumptions.*`), and inhabits all four Stage 2 Bridge certificates
(`Problems.WhiteBoxCert`, `Problems.LocalToGlobalCert`, `Problems.BlackBoxTesterCert`,
`Problems.UntestableCert`) plus `Problems.NearTransferContract`, `Problems.TheoremFamily`, and
kernel-checked `Problems.Dominates`:

1. **Failure of Task 1's tester on Task 2 (`qMod < p`)**:
   `foldedTarget p qMod` (and every `f ∈ foldedHypothesisClass p qMod`) violates left cancellation
   with uniform violation probability at least `1 / p³` (`groupLawTester_rejects_foldedModAdd`,
   `liftFoldedModAdd_not_mem_relabelHypothesisClass`).
2. **Genuine 2-query local tester (`foldedCommCheck`, `foldedCommTesterCert`)**:
   dimension-free `LocalToGlobal` constant `1 / 2` (`foldedCommCheck_localToGlobal_half`),
   `O(1 / ε² log (1 / δ))` localization (`locate_foldedMod_comm`), `Problems.LocalToGlobalCert` &
   `Problems.BlackBoxTesterCert` at `AccessModel.queries`, and kernel-checked `Problems.Dominates`
   over constant `c = 1` (`foldedComm_half_dominates_const`).
3. **Full-table `(π_in, π_out)`-invariant structural verifier (`foldedStructuralCheck`,
   `foldedStructuralTesterCert`) — NOT an `O(1)`-query local property tester**:
   combines commutativity, row-fiber histogram (`p` entries), pairwise row distinctness & peak
   degree (`p²` entries), and latent cyclic-group + folding factorization (`p²` queries & `O(p!)`
   permutation search per check; counting `LocalToGlobal` constant `p³`), exact prime
   characterization `mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck`, perfect
   completeness, Hoeffding `locate`, and `NearDetTask` transfer wired through
   `Problems.tester_compose_nearTransfer`.
4. **White-box certification (`Problems.WhiteBoxCert`)**:
   `foldedComposedArchWhiteBoxCert` (on `Objects.Architecture.Arch.seq`),
   `foldedLossBounded01WhiteBoxCert` (on `Objects.Objective.LossAtom`),
   `foldedSGDOptimizerWhiteBoxCert` (on `Objects.Optimizer.OptimizerSpec`), and
   `foldedMod_composed_arch_whitebox_checkable` (including `OpenTheory.Optimizer.sgd_eq_step` and
   `foldedWitnessSetup`).
5. **Untestability boundaries (`Problems.UntestableCert` & composite `MixtureOfIID` no-go)**:
   - `foldedPerm_untestableCert_queries` (`AccessModel.queries`, `tv_slack = 0`, all `n : ℕ`):
     the exact token relabelling `(π_in, π_out)` is provably untestable due to the carry-seam
     reflection `(seamFlipIn p, seamFlipOut p qMod)`, propagating downward to `.samples` and
     `.fixedDesign` via `Problems.untestable_of_le`;
   - `foldedMod_iid_vs_mixture_untestableCert_samples` (`AccessModel.samples`, `tv_slack = 0`,
     `n = 1`): exact `Sampling.IID` vs `Sampling.MixtureOfIID` indistinguishability on `BatchSetup`;
   - `foldedMod_iid_vs_mixture_untestable` (all `n : ℕ`, via
     `Impossibility.mixtureOfIID_undetectable'`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning TorchLean Spec
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Architecture OpenTheory.Objects.Objective OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.WhiteBox
open OpenTheory.Theorems.Bridge.Impossibility OpenTheory.Theorems.Bridge.EndToEndChain
open OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLawTester
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Bridge.FoldedModTester

/-! ## Section 0: Self-Contained Arithmetic & Carry-Seam Lemmas for `foldMod` -/

section ArithmeticHelpers

private theorem not_dvd_of_prime_lt (p qMod : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime qMod)
    (hqp : qMod < p) : ¬ (qMod ∣ p) := by
  intro hdvd
  rcases hp.eq_one_or_self_of_dvd qMod hdvd with h1 | hself
  · exact hq.ne_one h1
  · exact Nat.ne_of_lt hqp hself

/-- Failure of left cancellation for `foldedTarget p qMod` in the `qMod < p` regime, witnessed
explicitly by `a = 0`, `b₁ = 0`, `b₂ = (qMod : ZMod p)`. -/
theorem foldedTarget_not_left_cancel (p qMod : ℕ) [NeZero p] [NeZero qMod] (hqp : qMod < p) :
    ∃ a b₁ b₂ : ZMod p,
      b₁ ≠ b₂ ∧ foldedTarget p qMod (a, b₁) = foldedTarget p qMod (a, b₂) := by
  have hqpos : 0 < qMod := NeZero.pos qMod
  have hne : (0 : ZMod p) ≠ (qMod : ZMod p) := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hqp] at hval
    omega
  have heq : foldedTarget p qMod (0, 0) = foldedTarget p qMod (0, (qMod : ZMod p)) := by
    simp only [foldedTarget, addTarget, zero_add, foldMod, ZMod.val_zero, Nat.cast_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp, ZMod.natCast_self]
  exact ⟨0, 0, (qMod : ZMod p), hne, heq⟩

/-- Exact stage-2 fiber cardinality of `foldMod p qMod`. -/
private theorem card_foldMod_fiber (p qMod : ℕ) [NeZero p] [NeZero qMod] (y : ZMod qMod) :
    (Finset.univ.filter (fun s : ZMod p => foldMod p qMod s = y)).card =
      p / qMod + if y.val < p % qMod then 1 else 0 := by
  have hqpos : 0 < qMod := NeZero.pos qMod
  have hy_lt : y.val < qMod := ZMod.val_lt y
  have hdivmod : qMod * (p / qMod) + p % qMod = p := Nat.div_add_mod p qMod
  let k : ℕ := p / qMod + if y.val < p % qMod then 1 else 0
  have hbound : ∀ j : Fin k, j.val * qMod + y.val < p := by
    intro j
    by_cases hlt : y.val < p % qMod
    · have hj : j.val < p / qMod + 1 := by simpa [k, hlt] using j.isLt
      by_cases heq : j.val = p / qMod
      · rw [heq]; nlinarith
      · have hj' : j.val + 1 ≤ p / qMod := by omega
        have hmul : (j.val + 1) * qMod ≤ (p / qMod) * qMod := Nat.mul_le_mul_right qMod hj'
        have hmul' : j.val * qMod + qMod ≤ qMod * (p / qMod) := by linarith
        omega
    · have hj : j.val < p / qMod := by simpa [k, hlt] using j.isLt
      have hj' : j.val + 1 ≤ p / qMod := by omega
      have hmul : (j.val + 1) * qMod ≤ (p / qMod) * qMod := Nat.mul_le_mul_right qMod hj'
      have hmul' : j.val * qMod + qMod ≤ qMod * (p / qMod) := by linarith
      omega
  have hcard_k : (Finset.univ : Finset (Fin k)).card = k := by
    rw [Finset.card_univ, Fintype.card_fin]
  change (Finset.univ.filter (fun s : ZMod p => foldMod p qMod s = y)).card = k
  rw [← hcard_k]
  symm
  refine Finset.card_bij (fun (j : Fin k) _ => ((j.val * qMod + y.val : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold foldMod
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hbound j)]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  · intro j₁ _ j₂ _ heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hbound j₁), Nat.mod_eq_of_lt (hbound j₂)] at hval
    have hmul : j₁.val * qMod = j₂.val * qMod := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqpos hmul)
  · intro s hs
    rw [Finset.mem_filter] at hs
    have hmod : s.val % qMod = y.val := by
      have h1 := congrArg ZMod.val hs.2
      unfold foldMod at h1
      rwa [ZMod.val_natCast] at h1
    have hs_decomp : (s.val / qMod) * qMod + y.val = s.val := by
      rw [← hmod, mul_comm]
      exact Nat.div_add_mod s.val qMod
    have hs_lt : s.val < p := ZMod.val_lt s
    have hjk : s.val / qMod < k := by
      by_cases hlt : y.val < p % qMod
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have h1 : p / qMod + 1 ≤ s.val / qMod := by omega
        have h2 : p % qMod < qMod := Nat.mod_lt p hqpos
        have hmul : (p / qMod + 1) * qMod ≤ (s.val / qMod) * qMod := Nat.mul_le_mul_right qMod h1
        linarith
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have h1 : p / qMod ≤ s.val / qMod := by omega
        have hmul : (p / qMod) * qMod ≤ (s.val / qMod) * qMod := Nat.mul_le_mul_right qMod h1
        linarith
    refine ⟨⟨s.val / qMod, hjk⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hs_decomp, ZMod.natCast_zmod_val]

/-- Exact row fiber cardinality of `foldedTarget p qMod`. -/
private theorem card_foldedTarget_row_fiber (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (a : ZMod p) (y : ZMod qMod) :
    (Finset.univ.filter (fun b : ZMod p => foldedTarget p qMod (a, b) = y)).card =
      p / qMod + if y.val < p % qMod then 1 else 0 := by
  rw [← card_foldMod_fiber p qMod y]
  refine Finset.card_bij (fun b _ => a + b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, hb.2⟩
  · intro b₁ _ b₂ _ h
    exact add_left_cancel h
  · intro s hs
    rw [Finset.mem_filter] at hs
    refine ⟨s - a, ?_, add_sub_cancel a s⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [foldedTarget, addTarget] using hs.2

/-- The carry-seam input reflection `x ↦ ((p - 1) / 2 : ZMod p) - x` on `ZMod p`. -/
def seamFlipIn (p : ℕ) : Equiv.Perm (ZMod p) where
  toFun x := (((p - 1) / 2 : ℕ) : ZMod p) - x
  invFun x := (((p - 1) / 2 : ℕ) : ZMod p) - x
  left_inv x := by dsimp only; ring
  right_inv x := by dsimp only; ring

/-- The carry-seam output reflection `y ↦ ((p - 1 : ℕ) : ZMod qMod) - y` on `ZMod qMod`. -/
def seamFlipOut (p qMod : ℕ) : Equiv.Perm (ZMod qMod) where
  toFun y := ((p - 1 : ℕ) : ZMod qMod) - y
  invFun y := ((p - 1 : ℕ) : ZMod qMod) - y
  left_inv y := by dsimp only; ring
  right_inv y := by dsimp only; ring

private theorem seamFlipOut_mul_self (p qMod : ℕ) :
    seamFlipOut p qMod * seamFlipOut p qMod = 1 := by
  ext y
  simp [Equiv.Perm.mul_apply, seamFlipOut]

private theorem seamFlipIn_ne_one {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    seamFlipIn p ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (ZMod p) => σ 0) h
  simp only [seamFlipIn, Equiv.coe_fn_mk, sub_zero, Equiv.Perm.one_apply] at h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem foldMod_neg_one_sub {p qMod : ℕ} [NeZero p] [NeZero qMod] (s : ZMod p) :
    foldMod p qMod (-1 - s) = seamFlipOut p qMod (foldMod p qMod s) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hs_lt : s.val < p := ZMod.val_lt s
  have hrep : (-1 - s : ZMod p) = ((p - 1 - s.val : ℕ) : ZMod p) := by
    have hsum : (p - 1 - s.val : ℕ) + s.val + 1 = p := by omega
    have hadd : ((p - 1 - s.val : ℕ) : ZMod p) + (s + 1) = 0 := by
      calc ((p - 1 - s.val : ℕ) : ZMod p) + (s + 1)
          = ((p - 1 - s.val : ℕ) : ZMod p) + ((s.val : ℕ) : ZMod p) + 1 := by
              rw [ZMod.natCast_zmod_val, add_assoc]
        _ = ((p - 1 - s.val + s.val + 1 : ℕ) : ZMod p) := by push_cast; rfl
        _ = (p : ZMod p) := by rw [hsum]
        _ = 0 := ZMod.natCast_self p
    calc (-1 - s : ZMod p) = -(s + 1) := by ring
      _ = ((p - 1 - s.val : ℕ) : ZMod p) := (eq_neg_of_add_eq_zero_left hadd).symm
  have hval : (-1 - s : ZMod p).val = p - 1 - s.val := by
    rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold foldMod
  rw [hval]
  change (((p - 1 - s.val : ℕ) : ZMod qMod)) = ((p - 1 : ℕ) : ZMod qMod) - (s.val : ZMod qMod)
  have hle : s.val ≤ p - 1 := by omega
  rw [Nat.cast_sub hle]

/-- For every odd `p`, the carry-seam reflection `(seamFlipIn p, seamFlipOut p qMod)` stabilizes
`foldedTarget p qMod`. -/
theorem relabelFoldedTarget_seamFlip {p qMod : ℕ} [NeZero p] [NeZero qMod] (hodd : Odd p) :
    relabelFoldedTarget (seamFlipIn p) (seamFlipOut p qMod) = foldedTarget p qMod := by
  obtain ⟨m, rfl⟩ := hodd
  funext x
  rcases x with ⟨a, b⟩
  have h2c : (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) +
      (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) = -1 := by
    have hnat : (2 * m + 1 - 1) / 2 + (2 * m + 1 - 1) / 2 + 1 = 2 * m + 1 := by omega
    have h0 : (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) +
        (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) + 1 = 0 := by
      calc (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) +
            (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) + 1
          = (((2 * m + 1 - 1) / 2 + (2 * m + 1 - 1) / 2 + 1 : ℕ) : ZMod (2 * m + 1)) := by
              push_cast; rfl
        _ = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) := by rw [hnat]
        _ = 0 := ZMod.natCast_self (2 * m + 1)
    exact eq_neg_of_add_eq_zero_left h0
  have hsum : (seamFlipIn (2 * m + 1)).symm a + (seamFlipIn (2 * m + 1)).symm b = -1 - (a + b) := by
    change ((((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) - a) +
      ((((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) - b) = -1 - (a + b)
    calc (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) - a +
          ((((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) - b)
        = ((((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) +
            (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1))) - (a + b) := by ring
      _ = -1 - (a + b) := by rw [h2c]
  simp only [relabelFoldedTarget, foldedTarget, addTarget, hsum]
  rw [foldMod_neg_one_sub]
  simp [seamFlipOut]

private theorem foldMod_add_eq_iff (p qMod : ℕ) [NeZero p] [NeZero qMod] (s d : ZMod p) :
    foldMod p qMod (s + d) = foldMod p qMod s ↔
      (s.val + d.val < p ∧ qMod ∣ d.val) ∨ (p ≤ s.val + d.val ∧ qMod ∣ (p - d.val)) := by
  have hs_lt : s.val < p := ZMod.val_lt s
  have hd_lt : d.val < p := ZMod.val_lt d
  by_cases hlt : s.val + d.val < p
  · have hval : (s + d).val = s.val + d.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    have hiff : foldMod p qMod (s + d) = foldMod p qMod s ↔ qMod ∣ d.val := by
      unfold foldMod
      rw [hval, Nat.cast_add, add_eq_left, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h; exact Or.inl ⟨hlt, hiff.mp h⟩
    · rintro (⟨_, hdvd⟩ | ⟨hge, _⟩)
      · exact hiff.mpr hdvd
      · omega
  · have hge : p ≤ s.val + d.val := Nat.le_of_not_lt hlt
    have hval : (s + d).val = s.val + d.val - p := by
      rw [ZMod.val_add]
      have h1 : s.val + d.val = (s.val + d.val - p) + p := by omega
      conv_lhs => rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hiff : foldMod p qMod (s + d) = foldMod p qMod s ↔ qMod ∣ (p - d.val) := by
      unfold foldMod
      rw [hval]
      have hnat : (s.val + d.val - p) + (p - d.val) = s.val := by omega
      have hcast : ((s.val + d.val - p : ℕ) : ZMod qMod) + ((p - d.val : ℕ) : ZMod qMod) =
          (s.val : ZMod qMod) := by
        calc ((s.val + d.val - p : ℕ) : ZMod qMod) + ((p - d.val : ℕ) : ZMod qMod)
            = (((s.val + d.val - p) + (p - d.val) : ℕ) : ZMod qMod) := by push_cast; rfl
          _ = (s.val : ZMod qMod) := by rw [hnat]
      rw [← hcast, left_eq_add, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h; exact Or.inr ⟨hge, hiff.mp h⟩
    · rintro (⟨hlt', _⟩ | ⟨_, hdvd⟩)
      · omega
      · exact hiff.mpr hdvd

private theorem card_zmod_val_lt (p : ℕ) [NeZero p] {m : ℕ} (hm : m ≤ p) :
    (Finset.univ.filter (fun s : ZMod p => s.val < m)).card = m := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  refine Eq.trans ?_ hcard
  symm
  refine Finset.card_bij (fun (j : Fin m) _ => ((j.val : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hm)]
    exact j.isLt
  · intro j₁ _ j₂ _ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hm),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hm)] at hv
    exact Fin.ext hv
  · intro s hs
    rw [Finset.mem_filter] at hs
    exact ⟨⟨s.val, hs.2⟩, Finset.mem_univ _, ZMod.natCast_zmod_val s⟩

private theorem card_zmod_val_ge (p : ℕ) [NeZero p] {m : ℕ} (hm : m ≤ p) :
    (Finset.univ.filter (fun s : ZMod p => p - m ≤ s.val)).card = m := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  refine Eq.trans ?_ hcard
  symm
  refine Finset.card_bij (fun (j : Fin m) _ => ((p - m + j.val : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j₁ _ j₂ _ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  · intro s hs
    rw [Finset.mem_filter] at hs
    have hs_lt : s.val < p := ZMod.val_lt s
    refine ⟨⟨s.val - (p - m), by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    have hnat : p - m + (s.val - (p - m)) = s.val := by omega
    rw [hnat, ZMod.natCast_zmod_val]

private theorem card_foldMod_shift_agree (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (hndvd : ¬ (qMod ∣ p)) (d : ZMod p) :
    (Finset.univ.filter (fun s : ZMod p => foldMod p qMod (s + d) = foldMod p qMod s)).card =
      if d = 0 then p
      else if qMod ∣ d.val then p - d.val
      else if qMod ∣ (p - d.val) then d.val
      else 0 := by
  have hd_lt : d.val < p := ZMod.val_lt d
  by_cases hd0 : d = 0
  · subst hd0
    simp [ZMod.card]
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 => hd0 ((ZMod.val_eq_zero d).mp h0))
    by_cases h1 : qMod ∣ d.val
    · have h2 : ¬ (qMod ∣ (p - d.val)) := by
        intro h2'
        apply hndvd
        rw [← Nat.sub_add_cancel (le_of_lt hd_lt)]
        exact Nat.dvd_add h2' h1
      simp only [h1, ↓reduceIte]
      have hset : Finset.univ.filter (fun s : ZMod p =>
            foldMod p qMod (s + d) = foldMod p qMod s) =
          Finset.univ.filter (fun s : ZMod p => s.val < p - d.val) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, foldMod_add_eq_iff]
        constructor
        · rintro (⟨hlt, _⟩ | ⟨_, h2'⟩)
          · omega
          · exact absurd h2' h2
        · intro hlt
          exact Or.inl ⟨by omega, h1⟩
      rw [hset, card_zmod_val_lt p (by omega)]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : qMod ∣ (p - d.val)
      · simp only [h2, ↓reduceIte]
        have hset : Finset.univ.filter (fun s : ZMod p =>
              foldMod p qMod (s + d) = foldMod p qMod s) =
            Finset.univ.filter (fun s : ZMod p => p - d.val ≤ s.val) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, foldMod_add_eq_iff]
          constructor
          · rintro (⟨_, h1'⟩ | ⟨hge, _⟩)
            · exact absurd h1' h1
            · omega
          · intro hge
            exact Or.inr ⟨by omega, h2⟩
        rw [hset, card_zmod_val_ge p (le_of_lt hd_lt)]
      · simp only [h2, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _
        rw [foldMod_add_eq_iff]
        rintro (⟨_, h1'⟩ | ⟨_, h2'⟩)
        · exact h1 h1'
        · exact h2 h2'

private theorem card_foldMod_shift_agree_eq_sub_iff (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) (d : ZMod p) :
    (Finset.univ.filter (fun s : ZMod p =>
        foldMod p qMod (s + d) = foldMod p qMod s)).card = p - qMod ↔
      d = (qMod : ZMod p) ∨ d = -(qMod : ZMod p) := by
  have hndvd : ¬ (qMod ∣ p) := not_dvd_of_prime_lt p qMod hp hq hqp
  have hqpos : 0 < qMod := hq.pos
  have hd_lt : d.val < p := ZMod.val_lt d
  have hq_val : ((qMod : ZMod p)).val = qMod := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  have hnegq_eq : (-(qMod : ZMod p)) = ((p - qMod : ℕ) : ZMod p) := by
    have h0 : ((p - qMod : ℕ) : ZMod p) + (qMod : ZMod p) = 0 := by
      calc ((p - qMod : ℕ) : ZMod p) + (qMod : ZMod p)
          = ((p - qMod + qMod : ℕ) : ZMod p) := by push_cast; rfl
        _ = (p : ZMod p) := by rw [Nat.sub_add_cancel (le_of_lt hqp)]
        _ = 0 := ZMod.natCast_self p
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hnegq_val : (-(qMod : ZMod p)).val = p - qMod := by
    rw [hnegq_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [card_foldMod_shift_agree p qMod hndvd d]
  constructor
  · intro heq
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte] at heq; omega
    · simp only [hd0, ↓reduceIte] at heq
      by_cases h1 : qMod ∣ d.val
      · simp only [h1, ↓reduceIte] at heq
        have hdv : d.val = qMod := by omega
        left
        apply ZMod.val_injective p
        rw [hdv, hq_val]
      · simp only [h1, ↓reduceIte] at heq
        by_cases h2 : qMod ∣ (p - d.val)
        · simp only [h2, ↓reduceIte] at heq
          right
          apply ZMod.val_injective p
          rw [heq, hnegq_val]
        · simp only [h2, ↓reduceIte] at heq
          omega
  · rintro (rfl | rfl)
    · have hne0 : (qMod : ZMod p) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [hq_val, ZMod.val_zero] at this
        omega
      simp only [hne0, ↓reduceIte, hq_val, dvd_refl]
    · have hne0 : -(qMod : ZMod p) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [hnegq_val, ZMod.val_zero] at this
        omega
      have hndvd_sub : ¬ (qMod ∣ (p - qMod)) := by
        intro hsub
        apply hndvd
        rw [← Nat.sub_add_cancel (le_of_lt hqp)]
        exact Nat.dvd_add hsub (dvd_refl qMod)
      have hsubself : qMod ∣ p - (p - qMod) := by
        rw [Nat.sub_sub_self (le_of_lt hqp)]
      simp only [hne0, ↓reduceIte, hnegq_val, hndvd_sub, hsubself]

end ArithmeticHelpers

/-! ## Section 1: Why Task 1's `GroupLawTester` Fails on Task 2 (`qMod < p`) -/

section Task1Failure

/-- Canonical injection of `foldedTarget p qMod : ZMod p × ZMod p → ZMod qMod` into `ZMod p` via
the canonical residue representative `y.val ∈ {0, …, qMod - 1}`. -/
def liftFoldedModAdd (p qMod : ℕ) [NeZero p] [NeZero qMod] (x : ZMod p × ZMod p) : ZMod p :=
  ((foldedTarget p qMod x).val : ZMod p)

/-- Direct left-cancellation check on a binary operation `ZMod p × ZMod p → ZMod qMod`. -/
def foldedLeftCancelCheck {p qMod : ℕ} (f : ZMod p × ZMod p → ZMod qMod)
    (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  f (triple.1, triple.2.1) = f (triple.1, triple.2.2) → triple.2.1 = triple.2.2

/-- When `qMod < p`, lifting outputs from `ZMod qMod` into `ZMod p` preserves equality exactly. -/
theorem liftFoldedModAdd_eq_iff {p qMod : ℕ} [NeZero p] [NeZero qMod] (hqp : qMod < p)
    (x₁ x₂ : ZMod p × ZMod p) :
    liftFoldedModAdd p qMod x₁ = liftFoldedModAdd p qMod x₂ ↔
      foldedTarget p qMod x₁ = foldedTarget p qMod x₂ := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    unfold liftFoldedModAdd at hval
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hqp),
      Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) hqp)] at hval
    exact ZMod.val_injective qMod hval
  · intro h
    simp [liftFoldedModAdd, h]

/-- **Why Task 1's `GroupLawTester` rejects Task 2 (`qMod < p`)**: `foldedTarget p qMod` strictly
violates left cancellation, causing BOTH direct left-cancellation testing and Task 1's
`relabelGroupCheck` on `liftFoldedModAdd p qMod` to reject with probability at least `1 / p³`. -/
theorem groupLawTester_rejects_foldedModAdd {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hqp : qMod < p) :
    (∃ a b₁ b₂ : ZMod p,
      b₁ ≠ b₂ ∧ foldedTarget p qMod (a, b₁) = foldedTarget p qMod (a, b₂)) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        foldedLeftCancelCheck (foldedTarget p qMod) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        relabelGroupCheck (liftFoldedModAdd p qMod) := by
  obtain ⟨a, b₁, b₂, hne, heq⟩ := foldedTarget_not_left_cancel p qMod hqp
  have hcard_univ : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  have hp3_nonneg : (0 : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfail_direct : ¬ foldedLeftCancelCheck (foldedTarget p qMod) (a, b₁, b₂) :=
    fun h => hne (h heq)
  have hfail_lift : ¬ relabelGroupCheck (liftFoldedModAdd p qMod) (a, b₁, b₂) := by
    intro hgrp
    have hl := hgrp.2.2
    unfold leftCancelCheck at hl
    exact hne (hl ((liftFoldedModAdd_eq_iff hqp (a, b₁) (a, b₂)).mpr heq))
  have hrej_direct :
      ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
          foldedLeftCancelCheck (foldedTarget p qMod) := by
    rw [rej_uniformOn, hcard_univ]
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right ?_ hp3_nonneg
    have hpos : 1 ≤ (Finset.univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ¬ foldedLeftCancelCheck (foldedTarget p qMod) t)).card :=
      Finset.card_pos.mpr ⟨(a, b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail_direct⟩⟩
    exact_mod_cast hpos
  have hrej_lift :
      ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
          relabelGroupCheck (liftFoldedModAdd p qMod) := by
    rw [rej_uniformOn, hcard_univ]
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_right ?_ hp3_nonneg
    have hpos : 1 ≤ (Finset.univ.filter (fun t : ZMod p × ZMod p × ZMod p =>
        ¬ relabelGroupCheck (liftFoldedModAdd p qMod) t)).card :=
      Finset.card_pos.mpr ⟨(a, b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail_lift⟩⟩
    exact_mod_cast hpos
  exact ⟨⟨a, b₁, b₂, hne, heq⟩, hrej_direct, hrej_lift⟩

/-- Lifting `foldedTarget p qMod` into `ZMod p` for `qMod < p` never lies in Task 1's
`relabelHypothesisClass p`. -/
theorem liftFoldedModAdd_not_mem_relabelHypothesisClass {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hqp : qMod < p) :
    liftFoldedModAdd p qMod ∉ relabelHypothesisClass p := by
  intro hmem
  have hall := relabelGroupCheck_of_mem_relabelHypothesisClass hmem
  obtain ⟨a, b₁, b₂, hne, heq⟩ := foldedTarget_not_left_cancel p qMod hqp
  have hl := (hall (a, b₁, b₂)).2.2
  unfold leftCancelCheck at hl
  exact hne (hl ((liftFoldedModAdd_eq_iff hqp (a, b₁) (a, b₂)).mpr heq))

end Task1Failure

/-! ## Section 2: Purely `(π_in, π_out)`-Invariant 2-Query Local Check & Full-Table Verifier -/

section Checks

variable {p qMod : ℕ}

/-- Relabel an arbitrary binary operation `f : ZMod p × ZMod p → ZMod qMod` by an input
permutation `π_in` and an output permutation `π_out`. -/
def relabelFoldedOp (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) : ZMod p × ZMod p → ZMod qMod :=
  fun x => π_out (f (π_in.symm x.1, π_in.symm x.2))

theorem relabelFoldedOp_foldedTarget [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    relabelFoldedOp π_in π_out (foldedTarget p qMod) = relabelFoldedTarget π_in π_out := rfl

/-- **Genuine 2-query local commutativity tester** on `ZMod p × ZMod p → ZMod qMod`: evaluates
only `f (a, b)` and `f (b, a)` (2 queries per check; dimension-free `LocalToGlobal` constant `1/2`
and `O(1 / ε² log (1 / δ))` query complexity). -/
def foldedCommCheck (f : ZMod p × ZMod p → ZMod qMod) (pair : ZMod p × ZMod p) : Prop :=
  f (pair.1, pair.2) = f (pair.2, pair.1)

/-- Computable Boolean counterpart of `foldedCommCheck` (2 oracle queries per pair). -/
def foldedCommCheckBool (f : ZMod p × ZMod p → ZMod qMod) (pair : ZMod p × ZMod p) : Bool :=
  decide (f (pair.1, pair.2) = f (pair.2, pair.1))

theorem foldedCommCheckBool_eq_true_iff (f : ZMod p × ZMod p → ZMod qMod)
    (pair : ZMod p × ZMod p) :
    foldedCommCheckBool f pair = true ↔ foldedCommCheck f pair := by
  unfold foldedCommCheckBool foldedCommCheck
  rw [decide_eq_true_eq]

theorem foldedCommCheck_relabel_invariant
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a b : ZMod p) :
    foldedCommCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b) ↔
      foldedCommCheck f (a, b) := by
  simp [foldedCommCheck, relabelFoldedOp]

theorem foldedLeftCancelCheck_relabel_invariant
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a b c : ZMod p) :
    foldedLeftCancelCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b, π_in c) ↔
      foldedLeftCancelCheck f (a, b, c) := by
  simp [foldedLeftCancelCheck, relabelFoldedOp]

section StructuralChecks

variable [NeZero p]

/-- Row fiber size `#{b : ZMod p | f (a, b) = y}` for row `a` and output label `y`. -/
def rowFiberCard (f : ZMod p × ZMod p → ZMod qMod) (a : ZMod p) (y : ZMod qMod) : ℕ :=
  (Finset.univ.filter fun b : ZMod p => f (a, b) = y).card

/-- Pairwise row-agreement count `#{c : ZMod p | f (a, c) = f (b, c)}`. -/
def rowAgreeCard (f : ZMod p × ZMod p → ZMod qMod) (a b : ZMod p) : ℕ :=
  (Finset.univ.filter fun c : ZMod p => f (a, c) = f (b, c)).card

theorem rowFiberCard_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a : ZMod p) (y : ZMod qMod) :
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
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a b : ZMod p) :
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

/-- Single-row unbalanced histogram check (reads all `p` entries of row `a`). -/
def foldedRowHistogramCheck [NeZero qMod] (f : ZMod p × ZMod p → ZMod qMod) (a : ZMod p) : Prop :=
  (∀ y : ZMod qMod, rowFiberCard f a y = p / qMod ∨ rowFiberCard f a y = p / qMod + 1) ∧
  (Finset.univ.filter fun y : ZMod qMod => rowFiberCard f a y = p / qMod + 1).card = p % qMod

/-- Pairwise row-distinctness & peak-overlap seam balance check (inspects all `p²` table
entries). -/
def foldedSeamBalanceCheck (f : ZMod p × ZMod p → ZMod qMod) (pair : ZMod p × ZMod p) : Prop :=
  (pair.1 ≠ pair.2 → rowAgreeCard f pair.1 pair.2 < p) ∧
  (Finset.univ.filter fun u : ZMod p => rowAgreeCard f pair.1 u = p - qMod).card = 2

/-- Directed peak-overlap cycle anchored at `a`. -/
def IsPeakCycle (f : ZMod p × ZMod p → ZMod qMod) (a : ZMod p) (σ : Equiv.Perm (ZMod p)) : Prop :=
  σ 0 = a ∧ ∀ k : ZMod p, rowAgreeCard f (σ k) (σ (k + (qMod : ZMod p))) = p - qMod

/-- Carry-seam entry anchor along row `σ 0`. -/
def IsSeamAnchor (f : ZMod p × ZMod p → ZMod qMod) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) : Prop :=
  f (σ 0, σ s₀) = f (σ 0, σ (s₀ + (qMod : ZMod p))) ∧
  f (σ 0, σ (s₀ - 1)) ≠ f (σ 0, σ (s₀ - 1 + (qMod : ZMod p)))

/-- Output-alphabet bijectivity decoded directly from the `qMod` residues after `s₀`. -/
def IsOutputDecode (f : ZMod p × ZMod p → ZMod qMod)
    (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) : Prop :=
  Function.Injective (fun y : ZMod qMod => f (σ 0, σ (s₀ + (y.val : ZMod p))))

/-- **Canonical latent cyclic-group + folding factorization check** (`p²` queries & `O(p!)`
permutation search per check; full-table structural verifier, NOT an `O(1)`-query local check). -/
def foldedFactorCheck [NeZero qMod] (f : ZMod p × ZMod p → ZMod qMod)
    (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  (∃ σ : Equiv.Perm (ZMod p), ∃ s₀ : ZMod p,
    IsPeakCycle f triple.1 σ ∧ IsSeamAnchor f σ s₀ ∧ IsOutputDecode f σ s₀) ∧
  (∀ σ : Equiv.Perm (ZMod p), ∀ s₀ : ZMod p,
    IsPeakCycle f triple.1 σ → IsSeamAnchor f σ s₀ →
      f (triple.2.1, triple.2.2) =
        f (σ 0, σ (s₀ + ((foldMod p qMod (σ.symm triple.2.1 + σ.symm triple.2.2 - s₀)).val :
          ZMod p))))

/-- **Full-table `(π_in, π_out)`-invariant structural verifier for Task 2 — NOT an `O(1)`-query
local property tester**: reads all `p²` table entries and quantifies over `Equiv.Perm (ZMod p)`
(counting `LocalToGlobal` constant `p³`). Contrast explicitly with `foldedCommCheck` /
`locate_foldedMod_comm`, which IS a genuine 2-query local tester with dimension-free constant `1/2`. -/
def foldedStructuralCheck [NeZero qMod] (f : ZMod p × ZMod p → ZMod qMod)
    (triple : ZMod p × ZMod p × ZMod p) : Prop :=
  foldedCommCheck f (triple.1, triple.2.1) ∧
  foldedRowHistogramCheck f triple.1 ∧
  foldedSeamBalanceCheck f (triple.1, triple.2.1) ∧
  foldedFactorCheck f triple

theorem foldedRowHistogramCheck_relabel_invariant [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a : ZMod p) :
    foldedRowHistogramCheck (relabelFoldedOp π_in π_out f) (π_in a) ↔
      foldedRowHistogramCheck f a := by
  unfold foldedRowHistogramCheck
  have h1 :
      (∀ y : ZMod qMod,
        rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) y = p / qMod ∨
        rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) y = p / qMod + 1) ↔
      (∀ y : ZMod qMod, rowFiberCard f a y = p / qMod ∨ rowFiberCard f a y = p / qMod + 1) := by
    constructor
    · intro h y
      simpa [rowFiberCard_relabelFoldedOp] using h (π_out y)
    · intro h y
      have hrf := rowFiberCard_relabelFoldedOp π_in π_out f a (π_out.symm y)
      rw [Equiv.apply_symm_apply] at hrf
      rw [hrf]
      exact h (π_out.symm y)
  have hcard :
      (Finset.univ.filter fun y : ZMod qMod =>
        rowFiberCard (relabelFoldedOp π_in π_out f) (π_in a) y = p / qMod + 1).card =
      (Finset.univ.filter fun y : ZMod qMod => rowFiberCard f a y = p / qMod + 1).card := by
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
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a b : ZMod p) :
    foldedSeamBalanceCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b) ↔
      foldedSeamBalanceCheck f (a, b) := by
  unfold foldedSeamBalanceCheck
  have h1 :
      (π_in a ≠ π_in b → rowAgreeCard (relabelFoldedOp π_in π_out f) (π_in a) (π_in b) < p) ↔
      (a ≠ b → rowAgreeCard f a b < p) := by
    rw [rowAgreeCard_relabelFoldedOp, π_in.injective.ne_iff]
  have hcard :
      (Finset.univ.filter fun u : ZMod p =>
        rowAgreeCard (relabelFoldedOp π_in π_out f) (π_in a) u = p - qMod).card =
      (Finset.univ.filter fun u : ZMod p => rowAgreeCard f a u = p - qMod).card := by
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
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a : ZMod p) (σ : Equiv.Perm (ZMod p)) :
    IsPeakCycle (relabelFoldedOp π_in π_out f) (π_in a) (σ.trans π_in) ↔
      IsPeakCycle f a σ := by
  unfold IsPeakCycle
  simp only [Equiv.trans_apply, π_in.injective.eq_iff, rowAgreeCard_relabelFoldedOp]

omit [NeZero p] in
private theorem isSeamAnchor_relabel_iff
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) :
    IsSeamAnchor (relabelFoldedOp π_in π_out f) (σ.trans π_in) s₀ ↔
      IsSeamAnchor f σ s₀ := by
  unfold IsSeamAnchor
  simp [relabelFoldedOp, Equiv.trans_apply]

omit [NeZero p] in
private theorem isOutputDecode_relabel_iff
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (σ : Equiv.Perm (ZMod p)) (s₀ : ZMod p) :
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

theorem foldedFactorCheck_relabel_invariant [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a b c : ZMod p) :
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
              (σ 0, σ (s₀ + ((foldMod p qMod
                (σ.symm (π_in b) + σ.symm (π_in c) - s₀)).val : ZMod p)))) ↔
      (∀ σ : Equiv.Perm (ZMod p), ∀ s₀ : ZMod p,
        IsPeakCycle f a σ → IsSeamAnchor f σ s₀ →
          f (b, c) =
            f (σ 0, σ (s₀ + ((foldMod p qMod (σ.symm b + σ.symm c - s₀)).val : ZMod p)))) := by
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

theorem foldedStructuralCheck_relabel_invariant [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) (a b c : ZMod p) :
    foldedStructuralCheck (relabelFoldedOp π_in π_out f) (π_in a, π_in b, π_in c) ↔
      foldedStructuralCheck f (a, b, c) := by
  unfold foldedStructuralCheck
  rw [foldedCommCheck_relabel_invariant, foldedRowHistogramCheck_relabel_invariant,
    foldedSeamBalanceCheck_relabel_invariant, foldedFactorCheck_relabel_invariant]

theorem rej_foldedCommCheck_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) :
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

theorem rej_foldedLeftCancelCheck_relabelFoldedOp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) :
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

theorem rej_foldedStructuralCheck_relabelFoldedOp [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (f : ZMod p × ZMod p → ZMod qMod) :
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

/-- Every target `f ∈ foldedHypothesisClass p qMod` (for `qMod < p`) strictly violates left
cancellation with uniform violation probability at least `1 / p³`. -/
theorem groupLawTester_rejects_all_foldedHypothesisClass [NeZero qMod] (hqp : qMod < p)
    {f : ZMod p × ZMod p → ZMod qMod} (hf : f ∈ foldedHypothesisClass p qMod) :
    (∃ a b₁ b₂ : ZMod p, b₁ ≠ b₂ ∧ f (a, b₁) = f (a, b₂)) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedLeftCancelCheck f := by
  obtain ⟨⟨π_in, π_out⟩, rfl⟩ := hf
  change (∃ a b₁ b₂ : ZMod p,
      b₁ ≠ b₂ ∧ relabelFoldedTarget π_in π_out (a, b₁) = relabelFoldedTarget π_in π_out (a, b₂)) ∧
    ENNReal.ofReal (1 / ((p ^ 3 : ℕ) : ℝ)) ≤
      rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
        foldedLeftCancelCheck (relabelFoldedTarget π_in π_out)
  have hbase := groupLawTester_rejects_foldedModAdd (p := p) (qMod := qMod) hqp
  obtain ⟨a, b₁, b₂, hne, heq⟩ := hbase.1
  constructor
  · refine ⟨π_in a, π_in b₁, π_in b₂, π_in.injective.ne hne, ?_⟩
    simp [relabelFoldedTarget, heq]
  · rw [← relabelFoldedOp_foldedTarget π_in π_out, rej_foldedLeftCancelCheck_relabelFoldedOp]
    exact hbase.2.1

end StructuralChecks

end Checks

/-! ## Section 3: Exact Prime Characterization (`qMod < p`), Completeness & `LocalToGlobal` -/

section PrimeCharacterization

private theorem foldMod_natCast_val {p qMod : ℕ} [NeZero p] [NeZero qMod] (hqp : qMod < p)
    (y : ZMod qMod) : foldMod p qMod ((y.val : ℕ) : ZMod p) = y := by
  unfold foldMod
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt y) hqp), ZMod.natCast_zmod_val]

private theorem rowAgreeCard_foldedTarget {p qMod : ℕ} [NeZero p] [NeZero qMod] (a b : ZMod p) :
    rowAgreeCard (foldedTarget p qMod) a b =
      (Finset.univ.filter fun s : ZMod p =>
        foldMod p qMod (s + (a - b)) = foldMod p qMod s).card := by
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
    simpa [foldedTarget, addTarget, ha, hb] using hs.2

private theorem foldMod_add_q_eq_iff {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) (s : ZMod p) :
    foldMod p qMod (s + (qMod : ZMod p)) = foldMod p qMod s ↔ s.val + qMod < p := by
  have hndvd : ¬ (qMod ∣ p) := not_dvd_of_prime_lt p qMod hp hq hqp
  have hq_val : ((qMod : ZMod p)).val = qMod := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  have hs_lt : s.val < p := ZMod.val_lt s
  by_cases hlt : s.val + qMod < p
  · constructor
    · intro _; exact hlt
    · intro _
      unfold foldMod
      rw [ZMod.val_add, hq_val, Nat.mod_eq_of_lt hlt, Nat.cast_add, ZMod.natCast_self, add_zero]
  · constructor
    · intro heq
      exfalso
      have hge : p ≤ s.val + qMod := Nat.le_of_not_lt hlt
      have hval : (s + (qMod : ZMod p)).val = s.val + qMod - p := by
        rw [ZMod.val_add, hq_val]
        have h1 : s.val + qMod = (s.val + qMod - p) + p := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      unfold foldMod at heq
      rw [hval] at heq
      have hsum : ((s.val + qMod - p : ℕ) : ZMod qMod) + (p : ZMod qMod) = (s.val : ZMod qMod) := by
        calc ((s.val + qMod - p : ℕ) : ZMod qMod) + (p : ZMod qMod)
            = ((s.val + qMod - p + p : ℕ) : ZMod qMod) := by push_cast; rfl
          _ = ((s.val + qMod : ℕ) : ZMod qMod) := by rw [Nat.sub_add_cancel hge]
          _ = (s.val : ZMod qMod) + (qMod : ZMod qMod) := by push_cast; rfl
          _ = (s.val : ZMod qMod) := by rw [ZMod.natCast_self, add_zero]
      rw [heq] at hsum
      have hp0 : (p : ZMod qMod) = 0 :=
        add_left_cancel (a := (s.val : ZMod qMod)) (by simpa using hsum)
      exact hndvd ((ZMod.natCast_eq_zero_iff p qMod).mp hp0)
    · intro hlt'
      exact absurd hlt' hlt

private theorem foldMod_sub_q_eq_iff {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) (s : ZMod p) :
    foldMod p qMod (s - (qMod : ZMod p)) = foldMod p qMod s ↔ qMod ≤ s.val := by
  have hs_lt : s.val < p := ZMod.val_lt s
  have heq : foldMod p qMod (s - (qMod : ZMod p)) = foldMod p qMod s ↔
      foldMod p qMod ((s - (qMod : ZMod p)) + (qMod : ZMod p)) =
        foldMod p qMod (s - (qMod : ZMod p)) := by
    rw [sub_add_cancel, eq_comm]
  rw [heq, foldMod_add_q_eq_iff hp hq hqp (s - (qMod : ZMod p))]
  by_cases hle : qMod ≤ s.val
  · have hrep : s - (qMod : ZMod p) = ((s.val - qMod : ℕ) : ZMod p) := by
      symm
      apply eq_sub_of_add_eq
      calc ((s.val - qMod : ℕ) : ZMod p) + (qMod : ZMod p)
          = ((s.val - qMod + qMod : ℕ) : ZMod p) := by push_cast; rfl
        _ = (s.val : ZMod p) := by rw [Nat.sub_add_cancel hle]
        _ = s := ZMod.natCast_zmod_val s
    have hval : (s - (qMod : ZMod p)).val = s.val - qMod := by
      rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega
  · have hlt : s.val < qMod := Nat.lt_of_not_ge hle
    have hrep : s - (qMod : ZMod p) = ((p + s.val - qMod : ℕ) : ZMod p) := by
      symm
      apply eq_sub_of_add_eq
      calc ((p + s.val - qMod : ℕ) : ZMod p) + (qMod : ZMod p)
          = ((p + s.val - qMod + qMod : ℕ) : ZMod p) := by push_cast; rfl
        _ = ((p + s.val : ℕ) : ZMod p) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (p : ZMod p) + (s.val : ZMod p) := by push_cast; rfl
        _ = s := by rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
    have hval : (s - (qMod : ZMod p)).val = p + s.val - qMod := by
      rw [hrep, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega

private theorem peakCycle_foldedTarget_affine {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    {a : ZMod p} {σ : Equiv.Perm (ZMod p)} (hcyc : IsPeakCycle (foldedTarget p qMod) a σ) :
    (∀ k : ZMod p, σ k = a + k) ∨ (∀ k : ZMod p, σ k = a - k) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2q : 2 ≤ qMod := hq.two_le
  have h3p : 3 ≤ p := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hqne0 : (qMod : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ qMod := (ZMod.natCast_eq_zero_iff qMod p).mp h0
    have hle : p ≤ qMod := Nat.le_of_dvd hq.pos hdvd
    omega
  let δ : ZMod p → ZMod p := fun k => σ (k + (qMod : ZMod p)) - σ k
  have hδ_pm : ∀ k : ZMod p, δ k = (qMod : ZMod p) ∨ δ k = -(qMod : ZMod p) := by
    intro k
    have hcard := hcyc.2 k
    rw [rowAgreeCard_foldedTarget, card_foldMod_shift_agree_eq_sub_iff p qMod hp hq hqp] at hcard
    rcases hcard with h1 | h2
    · right
      dsimp only [δ]
      linear_combination -h1
    · left
      dsimp only [δ]
      linear_combination -h2
  have hδ_step : ∀ k : ZMod p, δ (k + (qMod : ZMod p)) = δ k := by
    intro k
    by_contra hne
    have hneg : δ (k + (qMod : ZMod p)) = -δ k := by
      rcases hδ_pm k with hk | hk <;> rcases hδ_pm (k + (qMod : ZMod p)) with hkq | hkq
      · exact absurd (hkq.trans hk.symm) hne
      · rw [hk, hkq]
      · rw [hk, hkq, neg_neg]
      · exact absurd (hkq.trans hk.symm) hne
    have hσeq : σ (k + (qMod : ZMod p) + (qMod : ZMod p)) = σ k := by
      have hzero : σ (k + (qMod : ZMod p) + (qMod : ZMod p)) - σ k = 0 := by
        calc σ (k + (qMod : ZMod p) + (qMod : ZMod p)) - σ k
            = δ (k + (qMod : ZMod p)) + δ k := by dsimp only [δ]; ring
          _ = -δ k + δ k := by rw [hneg]
          _ = 0 := neg_add_cancel _
      exact sub_eq_zero.mp hzero
    have hkeq : k + (qMod : ZMod p) + (qMod : ZMod p) = k := σ.injective hσeq
    have h2q0 : (2 : ZMod p) * (qMod : ZMod p) = 0 := by
      calc (2 : ZMod p) * (qMod : ZMod p)
          = (k + (qMod : ZMod p) + (qMod : ZMod p)) - k := by ring
        _ = k - k := by rw [hkeq]
        _ = 0 := sub_self k
    exact mul_ne_zero h2ne0 hqne0 h2q0
  let ε : ZMod p := if δ 0 = (qMod : ZMod p) then 1 else -1
  have hδ0 : δ 0 = ε * (qMod : ZMod p) := by
    dsimp only [ε]
    split_ifs with hpos
    · rw [hpos, one_mul]
    · rcases hδ_pm 0 with hpos' | hneg
      · exact absurd hpos' hpos
      · rw [hneg, neg_one_mul]
  have hδ_mul : ∀ m : ℕ, δ ((m : ZMod p) * (qMod : ZMod p)) = δ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : ((m + 1 : ℕ) : ZMod p) * (qMod : ZMod p) =
          (m : ZMod p) * (qMod : ZMod p) + (qMod : ZMod p) := by
        push_cast; ring
      rw [hm, hδ_step, ih]
  have hσ_mul : ∀ m : ℕ,
      σ ((m : ZMod p) * (qMod : ZMod p)) = a + ε * ((m : ZMod p) * (qMod : ZMod p)) := by
    intro m
    induction m with
    | zero => simp [hcyc.1]
    | succ m ih =>
      have hm : ((m + 1 : ℕ) : ZMod p) * (qMod : ZMod p) =
          (m : ZMod p) * (qMod : ZMod p) + (qMod : ZMod p) := by
        push_cast; ring
      have hstep : σ ((m : ZMod p) * (qMod : ZMod p) + (qMod : ZMod p)) =
          σ ((m : ZMod p) * (qMod : ZMod p)) + δ ((m : ZMod p) * (qMod : ZMod p)) := by
        dsimp only [δ]; ring
      rw [hm, hstep, ih, hδ_mul, hδ0]
      ring
  have hσ_aff : ∀ k : ZMod p, σ k = a + ε * k := by
    intro k
    let z : ZMod p := k * (qMod : ZMod p)⁻¹
    have hz : ((z.val : ℕ) : ZMod p) * (qMod : ZMod p) = k := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [z]
      rw [mul_assoc, inv_mul_cancel₀ hqne0, mul_one]
    have h1 := hσ_mul z.val
    rwa [hz] at h1
  by_cases hε : δ 0 = (qMod : ZMod p)
  · left
    intro k
    have hε1 : ε = 1 := by simp [ε, hε]
    rw [hσ_aff k, hε1, one_mul]
  · right
    intro k
    have hεn1 : ε = -1 := by simp [ε, hε]
    rw [hσ_aff k, hεn1]
    ring

private theorem foldedStructuralCheck_foldedTarget {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    (triple : ZMod p × ZMod p × ZMod p) :
    foldedStructuralCheck (foldedTarget p qMod) triple := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hndvd : ¬ (qMod ∣ p) := not_dvd_of_prime_lt p qMod hp hq hqp
  have h2q : 2 ≤ qMod := hq.two_le
  have h3p : 3 ≤ p := by omega
  rcases triple with ⟨a, b, c⟩
  refine ⟨foldedTarget_comm p qMod a b, ?_, ?_, ?_⟩
  · unfold foldedRowHistogramCheck
    have hfib : ∀ y : ZMod qMod,
        rowFiberCard (foldedTarget p qMod) a y = p / qMod + if y.val < p % qMod then 1 else 0 :=
      fun y => card_foldedTarget_row_fiber p qMod a y
    constructor
    · intro y
      rw [hfib y]
      split_ifs
      · right; rfl
      · left; omega
    · have hrem_lt : p % qMod < qMod := Nat.mod_lt p hq.pos
      have hset :
          (Finset.univ.filter fun y : ZMod qMod =>
              rowFiberCard (foldedTarget p qMod) a y = p / qMod + 1) =
            Finset.univ.filter fun y : ZMod qMod => y.val < p % qMod := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib y]
        split_ifs with hlt <;> simp [hlt]
      rw [hset]
      have hcard : (Finset.univ : Finset (Fin (p % qMod))).card = p % qMod := by
        rw [Finset.card_univ, Fintype.card_fin]
      refine Eq.trans ?_ hcard
      symm
      refine Finset.card_bij (fun (j : Fin (p % qMod)) _ => ((j.val : ℕ) : ZMod qMod)) ?_ ?_ ?_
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
  · unfold foldedSeamBalanceCheck
    constructor
    · intro hab
      rw [rowAgreeCard_foldedTarget, card_foldMod_shift_agree p qMod hndvd (a - b)]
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
      have hqne0 : (qMod : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ qMod := (ZMod.natCast_eq_zero_iff qMod p).mp h0
        have hle : p ≤ qMod := Nat.le_of_dvd hq.pos hdvd
        omega
      have hne_pair : a - (qMod : ZMod p) ≠ a + (qMod : ZMod p) := by
        intro heq
        have h2q0 : (2 : ZMod p) * (qMod : ZMod p) = 0 := by
          calc (2 : ZMod p) * (qMod : ZMod p)
              = (a + (qMod : ZMod p)) - (a - (qMod : ZMod p)) := by ring
            _ = 0 := by rw [heq, sub_self]
        exact mul_ne_zero h2ne0 hqne0 h2q0
      have hset :
          (Finset.univ.filter fun u : ZMod p =>
              rowAgreeCard (foldedTarget p qMod) a u = p - qMod) =
            {a - (qMod : ZMod p), a + (qMod : ZMod p)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, rowAgreeCard_foldedTarget,
          card_foldMod_shift_agree_eq_sub_iff p qMod hp hq hqp]
        constructor
        · rintro (h1 | h2)
          · left; linear_combination -h1
          · right; linear_combination -h2
        · rintro (rfl | rfl)
          · left; ring
          · right; ring
      rw [hset, Finset.card_pair hne_pair]
  · unfold foldedFactorCheck
    constructor
    · let σ : Equiv.Perm (ZMod p) := Equiv.addLeft a
      let s₀ : ZMod p := -(2 : ZMod p) * a
      refine ⟨σ, s₀, ?_, ?_, ?_⟩
      · refine ⟨by simp [σ], fun k => ?_⟩
        rw [rowAgreeCard_foldedTarget, card_foldMod_shift_agree_eq_sub_iff p qMod hp hq hqp]
        right
        simp only [σ, Equiv.coe_addLeft]
        ring
      · unfold IsSeamAnchor
        have hsum0 : σ 0 + σ s₀ = 0 := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        have hsum0q : σ 0 + σ (s₀ + (qMod : ZMod p)) = (qMod : ZMod p) := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        have hsum1 : σ 0 + σ (s₀ - 1) = -1 := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        have hsum1q : σ 0 + σ (s₀ - 1 + (qMod : ZMod p)) = -1 + (qMod : ZMod p) := by
          simp only [σ, s₀, Equiv.coe_addLeft]
          ring
        constructor
        · change foldMod p qMod (σ 0 + σ s₀) =
            foldMod p qMod (σ 0 + σ (s₀ + (qMod : ZMod p)))
          rw [hsum0, hsum0q]
          have h := (foldMod_add_q_eq_iff hp hq hqp 0).mpr
            (by rw [ZMod.val_zero, zero_add]; exact hqp)
          simpa using h.symm
        · change foldMod p qMod (σ 0 + σ (s₀ - 1)) ≠
            foldMod p qMod (σ 0 + σ (s₀ - 1 + (qMod : ZMod p)))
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
        have heval : ∀ y : ZMod qMod,
            foldedTarget p qMod (σ 0, σ (s₀ + (y.val : ZMod p))) = y := by
          intro y
          have hsum : σ 0 + σ (s₀ + (y.val : ZMod p)) = ((y.val : ℕ) : ZMod p) := by
            simp only [σ, s₀, Equiv.coe_addLeft]
            ring
          change foldMod p qMod (σ 0 + σ (s₀ + (y.val : ZMod p))) = y
          rw [hsum, foldMod_natCast_val hqp y]
        dsimp only at heq
        rwa [heval y₁, heval y₂] at heq
    · intro σ s₀ hcyc hseam
      rcases peakCycle_foldedTarget_affine hp hq hqp hcyc with hpos | hneg
      · set u : ZMod p := (2 : ZMod p) * a + s₀
        have hu_in : u.val + qMod < p := by
          have h1 : foldMod p qMod (u + (qMod : ZMod p)) = foldMod p qMod u := by
            have hs1 := hseam.1
            change foldMod p qMod (σ 0 + σ s₀) =
              foldMod p qMod (σ 0 + σ (s₀ + (qMod : ZMod p))) at hs1
            rw [hpos 0, hpos s₀, hpos (s₀ + (qMod : ZMod p))] at hs1
            have ha1 : a + 0 + (a + s₀) = u := by dsimp only [u]; ring
            have ha2 : a + 0 + (a + (s₀ + (qMod : ZMod p))) = u + (qMod : ZMod p) := by
              dsimp only [u]; ring
            rw [ha1, ha2] at hs1
            exact hs1.symm
          exact (foldMod_add_q_eq_iff hp hq hqp u).mp h1
        have hu_prev : ¬ ((u - 1).val + qMod < p) := by
          intro hlt
          have h1 := (foldMod_add_q_eq_iff hp hq hqp (u - 1)).mpr hlt
          apply hseam.2
          change foldMod p qMod (σ 0 + σ (s₀ - 1)) =
            foldMod p qMod (σ 0 + σ (s₀ - 1 + (qMod : ZMod p)))
          rw [hpos 0, hpos (s₀ - 1), hpos (s₀ - 1 + (qMod : ZMod p))]
          have ha1 : a + 0 + (a + (s₀ - 1)) = u - 1 := by dsimp only [u]; ring
          have ha2 : a + 0 + (a + (s₀ - 1 + (qMod : ZMod p))) = u - 1 + (qMod : ZMod p) := by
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
            σ 0 + σ (s₀ + ((foldMod p qMod (σ.symm b + σ.symm c - s₀)).val : ZMod p)) =
              ((foldMod p qMod (b + c)).val : ZMod p) := by
          rw [hpos 0, hpos _, harg]
          linear_combination hu0
        change foldMod p qMod (b + c) =
          foldMod p qMod
            (σ 0 + σ (s₀ + ((foldMod p qMod (σ.symm b + σ.symm c - s₀)).val : ZMod p)))
        rw [hrhs_arg, foldMod_natCast_val hqp]
      · set u : ZMod p := (2 : ZMod p) * a - s₀
        have hu_in : qMod ≤ u.val := by
          have h1 : foldMod p qMod (u - (qMod : ZMod p)) = foldMod p qMod u := by
            have hs1 := hseam.1
            change foldMod p qMod (σ 0 + σ s₀) =
              foldMod p qMod (σ 0 + σ (s₀ + (qMod : ZMod p))) at hs1
            rw [hneg 0, hneg s₀, hneg (s₀ + (qMod : ZMod p))] at hs1
            have ha1 : a - 0 + (a - s₀) = u := by dsimp only [u]; ring
            have ha2 : a - 0 + (a - (s₀ + (qMod : ZMod p))) = u - (qMod : ZMod p) := by
              dsimp only [u]; ring
            rw [ha1, ha2] at hs1
            exact hs1.symm
          exact (foldMod_sub_q_eq_iff hp hq hqp u).mp h1
        have hu_next : ¬ (qMod ≤ (u + 1).val) := by
          intro hge
          have h1 := (foldMod_sub_q_eq_iff hp hq hqp (u + 1)).mpr hge
          apply hseam.2
          change foldMod p qMod (σ 0 + σ (s₀ - 1)) =
            foldMod p qMod (σ 0 + σ (s₀ - 1 + (qMod : ZMod p)))
          rw [hneg 0, hneg (s₀ - 1), hneg (s₀ - 1 + (qMod : ZMod p))]
          have ha1 : a - 0 + (a - (s₀ - 1)) = u + 1 := by dsimp only [u]; ring
          have ha2 : a - 0 + (a - (s₀ - 1 + (qMod : ZMod p))) = u + 1 - (qMod : ZMod p) := by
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
            σ 0 + σ (s₀ + ((foldMod p qMod (σ.symm b + σ.symm c - s₀)).val : ZMod p)) =
              -1 - ((foldMod p qMod (-1 - (b + c))).val : ZMod p) := by
          rw [hneg 0, hneg _, harg]
          linear_combination hu_neg1
        change foldMod p qMod (b + c) =
          foldMod p qMod
            (σ 0 + σ (s₀ + ((foldMod p qMod (σ.symm b + σ.symm c - s₀)).val : ZMod p)))
        rw [hrhs_arg, foldMod_neg_one_sub, foldMod_natCast_val hqp, foldMod_neg_one_sub]
        have hinv : seamFlipOut p qMod (seamFlipOut p qMod (foldMod p qMod (b + c))) =
            foldMod p qMod (b + c) := by
          have h1 := congrArg (fun τ : Equiv.Perm (ZMod qMod) => τ (foldMod p qMod (b + c)))
            (seamFlipOut_mul_self p qMod)
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1
          exact h1
        exact hinv.symm

/-- **Exact deterministic completeness for all `(π_in, π_out)`**: for primes `qMod < p`, every
`relabelFoldedTarget π_in π_out` passes `foldedStructuralCheck` on every triple with zero
violation rate and is accepted on every query sequence for any threshold `τ ≥ 0`. -/
theorem foldedStructuralCheck_sound_for_all_perm {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    (∀ triple : ZMod p × ZMod p × ZMod p,
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) triple) ∧
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) = 0 ∧
    (∀ (τ : ℝ), 0 ≤ τ → ∀ (m : ℕ) (qs : Fin m → ZMod p × ZMod p × ZMod p),
      Accepts foldedStructuralCheck (relabelFoldedTarget π_in π_out) τ qs) := by
  have hall : ∀ triple : ZMod p × ZMod p × ZMod p,
      foldedStructuralCheck (relabelFoldedTarget π_in π_out) triple := by
    rintro ⟨a, b, c⟩
    rw [← relabelFoldedOp_foldedTarget π_in π_out]
    have h := foldedStructuralCheck_relabel_invariant π_in π_out (foldedTarget p qMod)
      (π_in.symm a) (π_in.symm b) (π_in.symm c)
    simp only [Equiv.apply_symm_apply] at h
    exact h.mpr (foldedStructuralCheck_foldedTarget hp hq hqp _)
  exact ⟨hall, rej_eq_zero_of_forall hall, fun τ hτ _ qs => accepts_of_forall hτ hall qs⟩

/-- **Perfect completeness of the full-table Task-2 structural verifier (`foldedStructuralCheck`)**:
for primes `qMod < p`, every `f ∈ foldedHypothesisClass p qMod` has exact violation rate `0` and is
rejected with probability `0` for every threshold `τ ≥ 0`. -/
theorem foldedModTester_complete {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    {f : ZMod p × ZMod p → ZMod qMod} (hf : f ∈ foldedHypothesisClass p qMod)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    rej (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) foldedStructuralCheck f = 0 ∧
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | ¬ Accepts foldedStructuralCheck f τ qs} = 0 := by
  obtain ⟨⟨π_in, π_out⟩, rfl⟩ := hf
  have hrej := (foldedStructuralCheck_sound_for_all_perm hp hq hqp π_in π_out).2.1
  exact ⟨hrej, reject_eq_zero hrej hτ m⟩

/-- **Exact prime characterization of `foldedHypothesisClass p qMod`**: for primes `qMod < p`,
`f ∈ foldedHypothesisClass p qMod` iff `f` passes `foldedStructuralCheck` on every triple. -/
theorem mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck
    {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    (f : ZMod p × ZMod p → ZMod qMod) :
    f ∈ foldedHypothesisClass p qMod ↔
      ∀ triple : ZMod p × ZMod p × ZMod p, foldedStructuralCheck f triple := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · rintro ⟨⟨π_in, π_out⟩, rfl⟩
    exact (foldedStructuralCheck_sound_for_all_perm hp hq hqp π_in π_out).1
  · intro hall
    obtain ⟨σ, s₀, hcyc, hseam, hdec⟩ := (hall (0, 0, 0)).2.2.2.1
    have h2q : 2 ≤ qMod := hq.two_le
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
    let π_out : Equiv.Perm (ZMod qMod) :=
      Equiv.ofBijective (fun y : ZMod qMod => f (σ 0, σ (s₀ + (y.val : ZMod p))))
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
    change π_out (foldMod p qMod (π_in.symm b + π_in.symm c)) = f (b, c)
    rw [hsum]
    exact hpred.symm

/-- **Counting `LocalToGlobal` inequality (`c = p³`) for the full-table Task-2 structural
verifier (`foldedStructuralCheck`)** (full-table verifier: `p²` queries & `O(p!)` permutation
search per check, NOT an `O(1)`-query local property tester). -/
theorem foldedModTester_localToGlobal {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p)))
      foldedStructuralCheck (foldedHypothesisClass p qMod) ((p ^ 3 : ℕ) : ℝ≥0∞) := by
  intro f
  by_cases hf : f ∈ foldedHypothesisClass p qMod
  · rw [distToSet_of_mem hf]
    exact zero_le
  · have hnotall : ¬ ∀ triple : ZMod p × ZMod p × ZMod p, foldedStructuralCheck f triple := by
      intro hall
      exact hf ((mem_foldedHypothesisClass_iff_forall_foldedStructuralCheck hp hq hqp f).mpr hall)
    push Not at hnotall
    obtain ⟨t₀, ht₀⟩ := hnotall
    have hcard_pos : 1 ≤ (Finset.univ.filter (fun triple : ZMod p × ZMod p × ZMod p =>
        ¬ foldedStructuralCheck f triple)).card :=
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
          (((Finset.univ.filter (fun triple : ZMod p × ZMod p × ZMod p =>
              ¬ foldedStructuralCheck f triple)).card : ℝ) / ((p ^ 3 : ℕ) : ℝ)) := by
        rw [mul_div_cancel₀ _ hp3_pos.ne']
        exact_mod_cast hcard_pos
      simpa using ENNReal.ofReal_le_ofReal hge1
    have hdist_le1 : distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedHypothesisClass p qMod) ≤ 1 := by
      refine (distToSet_le (g := foldedTarget p qMod)
        (show foldedTarget p qMod ∈ foldedHypothesisClass p qMod from
          ⟨(1, 1), relabelFoldedTarget_one p qMod⟩)).trans ?_
      exact taskDist_le_one f (foldedTarget p qMod)
    exact hdist_le1.trans hrej_ge

/-! ### Dimension-Free (`c = 1 / 2`) `LocalToGlobal` for `foldedCommCheck` -/

/-- The set of all commutative maps `ZMod p × ZMod p → ZMod qMod`. -/
def foldedSymmetricClass (p qMod : ℕ) : Set (ZMod p × ZMod p → ZMod qMod) :=
  {g | ∀ a b : ZMod p, g (a, b) = g (b, a)}

theorem foldedHypothesisClass_subset_foldedSymmetricClass {p qMod : ℕ} [NeZero p] [NeZero qMod] :
    foldedHypothesisClass p qMod ⊆ foldedSymmetricClass p qMod := by
  rintro f ⟨⟨π_in, π_out⟩, rfl⟩ a b
  exact relabelFoldedTarget_comm π_in π_out a b

/-- **Tight dimension-free `LocalToGlobal` for the genuine 2-query local tester `foldedCommCheck`
(constant `1 / 2`, independent of `p, qMod`)**. -/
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

/-- Constant-factor (`c = 1`) weakening of `foldedCommCheck_localToGlobal_half`. -/
theorem foldedCommCheck_localToGlobal_const {p qMod : ℕ} [NeZero p] :
    LocalToGlobal (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      foldedCommCheck (foldedSymmetricClass p qMod) 1 := by
  refine foldedCommCheck_localToGlobal_half.mono_const ?_
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 := ENNReal.ofReal_one

end PrimeCharacterization

/-! ## Section 4: Hoeffding Localization, `NearDetTask` Transfer & Black-Box Certificates -/

section HoeffdingBridge

/-- **Dimension-free Hoeffding localization for the genuine 2-query local commutativity tester
`foldedCommCheck`**. -/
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

/-- **Hoeffding soundness for the full-table Task-2 structural verifier (`foldedStructuralCheck`)**. -/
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

/-- **Bridge `locate` theorem for Task 2 (`foldedHypothesisClass p qMod`, primes `qMod < p`) via
the full-table structural verifier `foldedStructuralCheck`** (`p²` queries & `O(p!)` permutation
search per check; counting constant `p³`; NOT an `O(1)`-query local property tester). -/
theorem locate_foldedMod_prime {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    (f : ZMod p × ZMod p → ZMod qMod) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts foldedStructuralCheck f τ qs ∧
          ((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              (foldedHypothesisClass p qMod)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    (foldedModTester_localToGlobal hp hq hqp) (f := f) (Set.toFinite _).measurableSet ht m

/-- **Setup-level `NearDetTask` localization for Task 2** grounded onto `Objects.Setup` and
`Assumptions.Lattice.NearDetTask`. -/
theorem locate_foldedMod_near_prime {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (f : ZMod p × ZMod p → ZMod qMod) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m
        {qs | Accepts foldedStructuralCheck f τ qs ∧
          ∃ s : Setup (ZMod p × ZMod p) (ZMod qMod) O Θ U T D,
            Population.Uniform s.world.population ∧ Task.Deterministic s.world.task f ∧
            s ∉ (NearDetTask (((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ + t))
              (foldedHypothesisClass p qMod) :
                Region (ZMod p × ZMod p) (ZMod qMod) O Θ U T D)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_near (Q := uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) (τ := τ)
    (foldedModTester_localToGlobal hp hq hqp) (f := f) (Set.toFinite _).measurableSet ht m

/-- **Quantitative fixed-parameter `NearDetTask` risk transfer for Task 2** on `Objects.Setup`. -/
theorem foldedMod_near_risk_transfer {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds ((NearDetTask ε (foldedHypothesisClass p qMod) :
        Region (ZMod p × ZMod p) (ZMod qMod) O Θ U T D) ∩
        DetRiskRegular B θ ∩ DetRetaskBound (foldedHypothesisClass p qMod) θ b)
      fun s => realRisk s θ ≤ b + B * ε.toReal :=
  holds_nearDetTask (fun _ _ => measurable_of_countable _) hB0 hε

/-- Setup-level form of `foldedMod_near_risk_transfer`. -/
theorem foldedMod_risk_le_of_near {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    {s : Setup (ZMod p × ZMod p) (ZMod qMod) O Θ U T D}
    (hs : s ∈ (NearDetTask ε (foldedHypothesisClass p qMod) :
      Region (ZMod p × ZMod p) (ZMod qMod) O Θ U T D))
    (hreg : s ∈ DetRiskRegular B θ)
    (h : s ∈ DetRetaskBound (foldedHypothesisClass p qMod) θ b) :
    realRisk s θ ≤ b + B * ε.toReal :=
  foldedMod_near_risk_transfer hB0 hε s ⟨⟨hs, hreg⟩, h⟩

/-- **`Problems.LocalToGlobalCert`** for the genuine 2-query local tester `foldedCommCheck`
(`c = 1 / 2`, dimension-free). -/
def foldedCommLocalToGlobalCert (p qMod : ℕ) [NeZero p] :
    LocalToGlobalCert (ZMod p × ZMod p → ZMod qMod) (foldedSymmetricClass p qMod)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedSymmetricClass p qMod) ≤ ε}) :=
  (foldedCommCheck_localToGlobal_half (p := p) (qMod := qMod)).toLocalToGlobalCert fun _ hf =>
    rej_eq_zero_of_forall fun pair => hf pair.1 pair.2

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries`** for the genuine 2-query local
tester `foldedCommCheck`. -/
def foldedCommTesterCert (p qMod : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (ZMod p × ZMod p → ZMod qMod)
      (Fin m₀ → (ZMod p × ZMod p) × Bool)
      (foldedSymmetricClass p qMod)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedSymmetricClass p qMod) ≤ ε}) :=
  localCheckTesterCert (foldedCommCheck_localToGlobal_half (p := p) (qMod := qMod))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall fun pair => hf pair.1 pair.2)
    m₀ τ₀ hτ₀

theorem foldedComm_isBlackBoxTestable (p qMod : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (foldedSymmetricClass p qMod)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedSymmetricClass p qMod) ≤ ε}) :=
  localCheck_isBlackBoxTestable (foldedCommCheck_localToGlobal_half (p := p) (qMod := qMod))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall fun pair => hf pair.1 pair.2)
    m₀ τ₀ hτ₀

/-- **`Problems.LocalToGlobalCert`** for the full-table structural verifier `foldedStructuralCheck`
(`c = p ^ 3`, primes `qMod < p`). -/
def foldedStructuralLocalToGlobalCert {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    LocalToGlobalCert (ZMod p × ZMod p → ZMod qMod) (foldedHypothesisClass p qMod)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedHypothesisClass p qMod) ≤ ε}) :=
  (foldedModTester_localToGlobal hp hq hqp).toLocalToGlobalCert fun _ hf =>
    (foldedModTester_complete hp hq hqp hf le_rfl 0).1

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries`** for the full-table structural
verifier `foldedStructuralCheck` (full-table verifier: `p²` queries & `O(p!)` permutation search
per check; counting constant `p³`). -/
def foldedStructuralTesterCert {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (ZMod p × ZMod p → ZMod qMod)
      (Fin m₀ → (ZMod p × ZMod p × ZMod p) × Bool)
      (foldedHypothesisClass p qMod)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedHypothesisClass p qMod) ≤ ε}) :=
  localCheckTesterCert (foldedModTester_localToGlobal hp hq hqp)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => (foldedModTester_complete hp hq hqp hf le_rfl 0).1)
    m₀ τ₀ hτ₀

/-- **`Problems.BlackBoxTesterCert` on fixed-population deterministic `Setup` fibers** for
`foldedStructuralCheck` at `AccessModel.queries`. -/
def foldedStructuralSetupTesterCert {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert
      (DetSetupFiber (ZMod p × ZMod p) (ZMod qMod) O Θ U T D
        (uniformOn (Set.univ : Set (ZMod p × ZMod p))))
      (Fin m₀ → (ZMod p × ZMod p × ZMod p) × Bool)
      {s | s.val ∈ (TaskIn (foldedHypothesisClass p qMod) :
        Region (ZMod p × ZMod p) (ZMod qMod) O Θ U T D)}
      (fun ε => {s | s.val ∈ (NearDetTask ε (foldedHypothesisClass p qMod) :
        Region (ZMod p × ZMod p) (ZMod qMod) O Θ U T D)}) :=
  localCheckSetupTesterCert (foldedModTester_localToGlobal hp hq hqp)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => (foldedModTester_complete hp hq hqp hf le_rfl 0).1)
    m₀ τ₀ hτ₀

theorem foldedStructural_isBlackBoxTestable {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (foldedHypothesisClass p qMod)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        (foldedHypothesisClass p qMod) ≤ ε}) :=
  localCheck_isBlackBoxTestable (foldedModTester_localToGlobal hp hq hqp)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => (foldedModTester_complete hp hq hqp hf le_rfl 0).1)
    m₀ τ₀ hτ₀

/-- **`Problems.NearTransferContract`** (`TransferChannel.fixedParam`) for folded modular addition
on uniform deterministic `Objects.Setup` fibers. -/
def foldedMod_nearTransferContract (p qMod : ℕ) [NeZero p] [NeZero qMod]
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (θ : Θ) (B : ℝ) (hB0 : 0 ≤ B) :
    NearTransferContract
      (DetSetupFiber (ZMod p × ZMod p) (ZMod qMod) O Θ U T D
        (uniformOn (Set.univ : Set (ZMod p × ZMod p)))) :=
  detFiberTransferContract (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (foldedHypothesisClass p qMod) (fun _ _ => measurable_of_countable _) θ B hB0

/-- **End-to-end fixed-parameter composition** for folded modular addition wired directly through
`Problems.tester_compose_nearTransfer`. -/
theorem foldedMod_tester_compose_transfer {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (m₀ : ℕ) (τ₀ t : ℝ) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t)
    (s : DetSetupFiber (ZMod p × ZMod p) (ZMod qMod) O Θ U T D
      (uniformOn (Set.univ : Set (ZMod p × ZMod p))))
    (hreg : s.val ∈ DetRiskRegular B θ)
    (hretask : s.val ∈ DetRetaskBound (foldedHypothesisClass p qMod) θ b) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p × ZMod p))) m₀).map
        (queryOutcomeMap foldedStructuralCheck s.target (m₀ := m₀)))
        {ω | acceptsTranscript τ₀ ω ∧
          b + B * (((p ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ₀ + t)).toReal < realRisk s.val θ} ≤
      ENNReal.ofReal (Real.exp (-2 * m₀ * t ^ 2)) :=
  fixedParam_tester_compose_transfer (fun _ _ => measurable_of_countable _)
    (ENNReal.natCast_ne_top (p ^ 3))
    (foldedModTester_localToGlobal hp hq hqp)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => (foldedModTester_complete hp hq hqp hf le_rfl 0).1)
    θ b B hB0 m₀ τ₀ t hτ₀ ht s hreg hretask

end HoeffdingBridge

/-! ## Section 5: White-Box Certificates & Untestability Boundaries (`WhiteBoxCert`, `UntestableCert`) -/

section Boundaries

/-- Family of single-example data laws generated by `ModArith.foldedWitnessSetup p qMod π_in π_out n`
across all input/output token relabellings `(π_in, π_out)`. -/
def foldedSettingDataLaws (p qMod : ℕ) [NeZero p] [NeZero qMod] (n : ℕ) :
    Set (Measure ((ZMod p × ZMod p) × ZMod qMod)) :=
  {ρ | ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
    ρ = (foldedWitnessSetup p qMod π_in π_out n).world.dataLaw}

theorem isProbabilityMeasure_foldedWitnessSetup_dataLaw (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (n : ℕ) :
    IsProbabilityMeasure (foldedWitnessSetup p qMod π_in π_out n).world.dataLaw := by
  change IsProbabilityMeasure
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask π_in π_out)
  infer_instance

/-- **`Problems.WhiteBoxCert`** for a two-stage sequentially composed `Objects.Architecture.Arch`
term `Arch.seq t₁ t₂`, certifying exact depth `≤ k`, width `≤ w`, and additive parameter count
`numParams (ps₁ ++ ps₂) ≤ B₁ + B₂`. -/
def foldedComposedArchWhiteBoxCert {ps₁ ps₂ : List Shape} {σ τ ρ : Shape}
    (k w B₁ B₂ : ℕ) :
    WhiteBoxCert (fun pair : Arch ps₁ [σ] [τ] × Arch ps₂ [τ] [ρ] =>
      (Arch.seq pair.1 pair.2).depth ≤ k ∧
      (Arch.seq pair.1 pair.2).width ≤ w ∧
      Arch.numParams (ps₁ ++ ps₂) ≤ B₁ + B₂) where
  check := fun pair =>
    (depthLECert k).check (Arch.seq pair.1 pair.2) &&
    (widthLECert w).check pair.1 &&
    (widthLECert w).check pair.2 &&
    (numParamsLECert B₁).check pair.1 &&
    (numParamsLECert B₂).check pair.2
  sound := fun pair hchk => by
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hdep, hw1⟩, hw2⟩, hb1⟩, hb2⟩
    refine ⟨(depthLECert k).sound _ hdep, ?_, ?_⟩
    · rw [Arch.width_seq]
      exact max_le ((widthLECert w).sound _ hw1) ((widthLECert w).sound _ hw2)
    · rw [Arch.numParams_append]
      exact Nat.add_le_add ((numParamsLECert B₁).sound _ hb1) ((numParamsLECert B₂).sound _ hb2)

/-- **`Problems.WhiteBoxCert`** for Task-2 `LossAtom` boundedness in `[0, 1]` (reusing
`WhiteBox.lossAtomBounded01Cert`). -/
def foldedLossBounded01WhiteBoxCert (qMod : ℕ) :
    WhiteBoxCert (fun atom : LossAtom (ZMod qMod) (ZMod qMod) =>
      Objective.Bounded01 atom.evalEReal) :=
  lossAtomBounded01Cert

/-- **`Problems.WhiteBoxCert`** for deterministic `OptimizerSpec` certification (reusing
`WhiteBox.optimizerDeterministicCert`). -/
def foldedSGDOptimizerWhiteBoxCert {Z : Type*} {n : ℕ} {ps : List Shape} :
    WhiteBoxCert (fun spec : OptimizerSpec =>
      ∀ (hdisc : spec.update ≠ .gradientFlow) (cfg : UpdateConfig spec.update ps)
        (initParamLaw : Measure (TensorPack ℝ ps))
        (fullGrad : (Fin n → Z) → TensorPack ℝ ps → TensorPack ℝ ps)
        (perExGrad : Z → TensorPack ℝ ps → TensorPack ℝ ps)
        [MeasurableSpace (spec.StateType ps)],
        Assumptions.Learner.Optimizer.Deterministic
          (spec.evalDiscrete hdisc cfg initParamLaw fullGrad perExGrad)
          (fun t d u => applyOneStep spec cfg t u (fullGrad d (spec.gradEvalPoint u)))) :=
  optimizerDeterministicCert

/-- **White-box checkability for a two-stage sequentially composed `Objects.Architecture.Arch`,
TorchLean SGD update, and Task-2 `LossAtom.zeroOne` loss (`ε = 0, δ = 0`)**. -/
theorem foldedMod_composed_arch_whitebox_checkable
    {p qMod n : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    {Θ : Type*} {ps₁ ps₂ : List Shape} {σ τ ρ s : Shape}
    (t₁ : Arch ps₁ [σ] [τ])
    (t₂ : Arch ps₂ [τ] [ρ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ ρ)
    (harch : Architecture.ArchitectureIs (Arch.seq t₁ t₂) model)
    (k w B₁ B₂ : ℕ)
    (hchk : (foldedComposedArchWhiteBoxCert k w B₁ B₂).check (t₁, t₂) = true)
    (state : Optim.SGD.State ℝ s)
    (parameters gradients : Tensor ℝ s) :
    Architecture.DepthLE k (Arch.seq t₁ t₂) model ∧
    Architecture.WidthLE w (Arch.seq t₁ t₂) model ∧
    Arch.numParams (ps₁ ++ ps₂) ≤ B₁ + B₂ ∧
    (Optim.SGD.update state parameters gradients).parameters =
      Optim.GD.step state.learningRate (fun _ => gradients) parameters ∧
    Objective.Bounded01 (foldedWitnessSetup p qMod π_in π_out n).loss := by
  have hsound := (foldedComposedArchWhiteBoxCert k w B₁ B₂).sound (t₁, t₂) hchk
  refine ⟨⟨harch, hsound.1⟩, ⟨harch, hsound.2.1⟩, hsound.2.2,
    OpenTheory.Optimizer.sgd_eq_step state parameters gradients, ?_⟩
  exact (foldedLossBounded01WhiteBoxCert qMod).sound (LossAtom.zeroOne (ZMod qMod)) rfl

/-- **Sample-access impossibility (`provablyUntestable`) for `IID` vs `MixtureOfIID` on Task 2**
for ALL sample sizes `n : ℕ` (via `Impossibility.mixtureOfIID_undetectable'`). -/
theorem foldedMod_iid_vs_mixture_untestable
    {p qMod n : ℕ} [NeZero p] [NeZero qMod]
    {M : Measure (Measure ((ZMod p × ZMod p) × ZMod qMod))} [IsProbabilityMeasure M]
    {S : BatchSampling (ZMod p × ZMod p) (ZMod qMod) n}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ foldedSettingDataLaws p qMod n)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → (ZMod p × ZMod p) × ZMod qMod) → ℝ≥0∞}
    (hφ : Measurable φ) {α : ℝ≥0∞}
    (hLevel : ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
      (∫⁻ d, φ d ∂sampleLaw (foldedWitnessSetup p qMod π_in π_out n).world.dataLaw n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α := by
  have hM' : ∀ᵐ ρ ∂M, ρ ∈ foldedSettingDataLaws p qMod n ∧ IsProbabilityMeasure ρ :=
    hM.mono fun ρ hρ => by
      rcases hρ with ⟨π_in, π_out, rfl⟩
      exact ⟨⟨π_in, π_out, rfl⟩,
        isProbabilityMeasure_foldedWitnessSetup_dataLaw p qMod π_in π_out n⟩
  refine mixtureOfIID_undetectable' hM' hS hφ ?_
  rintro ρ ⟨π_in, π_out, rfl⟩ _
  exact hLevel π_in π_out

/-- **`Problems.UntestableCert` at `AccessModel.queries` (`tv_slack = 0`, all `n : ℕ`)**:
for any primes `qMod < p`, the exact token relabelling pair `(π_in, π_out)` is provably
untestable even with full query/truth-table access, witnessed by `(1, 1)` vs the non-identity
carry-seam reflection `(seamFlipIn p, seamFlipOut p qMod)` which induces the IDENTICAL target
function `foldedTarget p qMod` (`relabelFoldedTarget_seamFlip`). -/
def foldedPerm_untestableCert_queries {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    UntestableCert (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod))
      (ZMod p × ZMod p → ZMod qMod)
      {((1 : Equiv.Perm (ZMod p)), (1 : Equiv.Perm (ZMod qMod)))} where
  access := .queries
  obsLaw := fun pair => Measure.dirac (relabelFoldedTarget pair.1 pair.2)
  witnessIn := (1, 1)
  witnessOut := (seamFlipIn p, seamFlipOut p qMod)
  mem_in := rfl
  not_mem_out := fun hmem => by
    have h2q : 2 ≤ qMod := hq.two_le
    have h3p : 3 ≤ p := by omega
    have h1 : seamFlipIn p = 1 := congrArg Prod.fst hmem
    exact seamFlipIn_ne_one h3p h1
  tv_slack := 0
  indistinguishable := by
    have h2q : 2 ≤ qMod := hq.two_le
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hEq : relabelFoldedTarget (seamFlipIn p) (seamFlipOut p qMod) =
        relabelFoldedTarget (1 : Equiv.Perm (ZMod p)) (1 : Equiv.Perm (ZMod qMod)) :=
      (relabelFoldedTarget_seamFlip hodd).trans (relabelFoldedTarget_one p qMod).symm
    rw [← hEq, Metrics.tvDist_self]

/-- Exact token relabelling `(π_in, π_out)` is `Problems.IsUntestableAt .queries` with slack `0`. -/
theorem foldedPerm_isUntestable_queries {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    IsUntestableAt .queries
      ({((1 : Equiv.Perm (ZMod p)), (1 : Equiv.Perm (ZMod qMod)))} :
        Set (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod))) 0 :=
  ⟨ZMod p × ZMod p → ZMod qMod, inferInstance,
    foldedPerm_untestableCert_queries hp hq hqp, le_rfl, le_rfl⟩

/-- Downward propagation via `Problems.untestable_of_le`: exact `(π_in, π_out)` is untestable at
`AccessModel.samples` with slack `0`. -/
theorem foldedPerm_isUntestable_samples {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    IsUntestableAt .samples
      ({((1 : Equiv.Perm (ZMod p)), (1 : Equiv.Perm (ZMod qMod)))} :
        Set (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod))) 0 :=
  untestable_of_le samples_le_queries (foldedPerm_isUntestable_queries hp hq hqp)

/-- Downward propagation via `Problems.untestable_of_le`: exact `(π_in, π_out)` is untestable at
`AccessModel.fixedDesign` with slack `0`. -/
theorem foldedPerm_isUntestable_fixedDesign {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    IsUntestableAt .fixedDesign
      ({((1 : Equiv.Perm (ZMod p)), (1 : Equiv.Perm (ZMod qMod)))} :
        Set (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod))) 0 :=
  untestable_of_le fixedDesign_le_queries (foldedPerm_isUntestable_queries hp hq hqp)

section IIDVsMixtureUntestableCert

private def foldedTwoPointKernel (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    Kernel (ZMod p × ZMod p) (ZMod qMod) :=
  Kernel.ofFunOfCountable fun x =>
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (foldedTarget p qMod x) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (relabelFoldedTarget (1 : Equiv.Perm (ZMod p))
      (Equiv.swap (0 : ZMod qMod) 1) x)

private instance instIsMarkovFoldedTwoPointKernel (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    IsMarkovKernel (foldedTwoPointKernel p qMod) := by
  constructor
  intro x
  constructor
  change (((2⁻¹ : ℝ≥0∞) • Measure.dirac (foldedTarget p qMod x) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (relabelFoldedTarget (1 : Equiv.Perm (ZMod p))
      (Equiv.swap (0 : ZMod qMod) 1) x) : Measure (ZMod qMod)) Set.univ) = 1
  simp [ENNReal.inv_two_add_inv_two]

private def foldedMixMeasure (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    Measure (Measure ((ZMod p × ZMod p) × ZMod qMod)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (foldedIIDWitnessSetup p qMod 1 1 1).world.dataLaw +
  (2⁻¹ : ℝ≥0∞) • Measure.dirac
    (foldedIIDWitnessSetup p qMod 1 (Equiv.swap (0 : ZMod qMod) 1) 1).world.dataLaw

private theorem sampleLaw_one_singleton {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (g : Fin 1 → Z) :
    sampleLaw μ 1 {g} = μ {g 0} := by
  have hpi : ({g} : Set (Fin 1 → Z)) = Set.univ.pi (fun i => {g i}) := by
    ext h
    simp [funext_iff]
  rw [hpi]
  change Measure.pi (fun _ : Fin 1 => μ) (Set.univ.pi (fun i => {g i})) = μ {g 0}
  rw [Measure.pi_pi]
  simp

private theorem compProd_singleton_finite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) [SFinite P] (κ : Kernel X Y) [IsSFiniteKernel κ] (x : X) (y : Y) :
    (P ⊗ₘ κ) {(x, y)} = P {x} * κ x {y} := by
  have hprod : ({(x, y)} : Set (X × Y)) = {x} ×ˢ {y} := by
    ext ⟨a, b⟩; simp
  rw [hprod, Measure.compProd_apply ((measurableSet_singleton x).prod (measurableSet_singleton y))]
  have hsec : ∀ a : X, Prod.mk a ⁻¹' ({x} ×ˢ {y} : Set (X × Y)) =
      if a = x then {y} else ∅ := by
    intro a
    ext b
    by_cases hax : a = x <;> simp [hax]
  simp_rw [hsec]
  have hind : (fun a : X => κ a (if a = x then {y} else ∅)) =
      Set.indicator {x} (fun _ => κ x {y}) := by
    funext a
    by_cases hax : a = x <;> simp [hax]
  rw [hind, lintegral_indicator (measurableSet_singleton x), lintegral_const,
    Measure.restrict_apply_univ, mul_comm]

private theorem lintegral_dirac_of_subtype_measurable {α : Type*} [MeasurableSpace α]
    {P : Set α} (hP : MeasurableSet P) {a : α} (ha : a ∈ P) {f : α → ℝ≥0∞}
    (hf : Measurable (fun x : P => f x.val)) :
    (∫⁻ x, f x ∂Measure.dirac a) = f a := by
  have hMP : (Measure.dirac a).restrict P = Measure.dirac a := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    change Measure.dirac a Pᶜ = 0
    simp [Measure.dirac_apply' _ hP.compl, ha]
  have hAE : AEMeasurable f (Measure.dirac a) := by
    rw [← hMP]
    exact aemeasurable_restrict_of_measurable_subtype hP hf
  have hmap : Measure.dirac a = (Measure.dirac (⟨a, ha⟩ : P)).map Subtype.val :=
    (Measure.map_dirac' measurable_subtype_coe ⟨a, ha⟩).symm
  rw [hmap] at hAE ⊢
  rw [lintegral_map' hAE measurable_subtype_coe.aemeasurable]
  exact lintegral_dirac' (⟨a, ha⟩ : P) hf

private theorem folded_mix_bind_eq_sampleLaw_one (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    (foldedMixMeasure p qMod).bind (fun ρ => sampleLaw ρ 1) =
      sampleLaw ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ
        foldedTwoPointKernel p qMod) 1 := by
  have hprob1 : IsProbabilityMeasure (foldedIIDWitnessSetup p qMod 1 1 1).world.dataLaw := by
    change IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask 1 1)
    infer_instance
  have hprob2 : IsProbabilityMeasure
      (foldedIIDWitnessSetup p qMod 1 (Equiv.swap (0 : ZMod qMod) 1) 1).world.dataLaw := by
    change IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ
        relabelFoldedTask 1 (Equiv.swap (0 : ZMod qMod) 1))
    infer_instance
  have hprobM : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ foldedTwoPointKernel p qMod) :=
    inferInstance
  let P : Set (Measure ((ZMod p × ZMod p) × ZMod qMod)) := {ρ | IsProbabilityMeasure ρ}
  have hP : MeasurableSet P := by
    simpa only [P, Set.preimage, Set.mem_singleton_iff, ← isProbabilityMeasure_iff] using
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have hAE : AEMeasurable (fun ρ : Measure ((ZMod p × ZMod p) × ZMod qMod) => sampleLaw ρ 1)
      (foldedMixMeasure p qMod) := by
    have hMP : (foldedMixMeasure p qMod).restrict P = foldedMixMeasure p qMod := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      change foldedMixMeasure p qMod Pᶜ = 0
      simp only [foldedMixMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hP.compl, Set.indicator_apply, Set.mem_compl_iff, P,
        Set.mem_ofPred_eq, hprob1, hprob2, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
    rw [← hMP]
    exact aemeasurable_restrict_of_measurable_subtype hP (measurable_sampleLaw 1)
  refine Measure.ext_of_singleton fun g => ?_
  have hmeas_g : Measurable (fun x : P => (sampleLaw x.val 1) {g}) :=
    (Measure.measurable_coe (measurableSet_singleton g)).comp (measurable_sampleLaw 1)
  rw [Measure.bind_apply (measurableSet_singleton g) hAE, sampleLaw_one_singleton]
  simp only [foldedMixMeasure, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_dirac_of_subtype_measurable hP hprob1 hmeas_g,
    lintegral_dirac_of_subtype_measurable hP hprob2 hmeas_g,
    sampleLaw_one_singleton, sampleLaw_one_singleton]
  rcases hpair : g 0 with ⟨x, y⟩
  change 2⁻¹ * ((uniformOn Set.univ ⊗ₘ relabelFoldedTask 1 1) {(x, y)}) +
      2⁻¹ * ((uniformOn Set.univ ⊗ₘ relabelFoldedTask 1 (Equiv.swap 0 1)) {(x, y)}) =
    (uniformOn Set.univ ⊗ₘ foldedTwoPointKernel p qMod) {(x, y)}
  rw [compProd_singleton_finite, compProd_singleton_finite, compProd_singleton_finite]
  have hk1 : relabelFoldedTask (p := p) (qMod := qMod) 1 1 x {y} =
      Measure.dirac (foldedTarget p qMod x) {y} := by
    simp [relabelFoldedTask, Kernel.deterministic_apply, relabelFoldedTarget_one]
  have hk2 : relabelFoldedTask (p := p) (qMod := qMod) 1 (Equiv.swap 0 1) x {y} =
      Measure.dirac (relabelFoldedTarget (1 : Equiv.Perm (ZMod p)) (Equiv.swap 0 1) x) {y} := by
    simp [relabelFoldedTask, Kernel.deterministic_apply]
  have hkm : foldedTwoPointKernel p qMod x {y} =
      2⁻¹ * Measure.dirac (foldedTarget p qMod x) {y} +
      2⁻¹ * Measure.dirac (relabelFoldedTarget (1 : Equiv.Perm (ZMod p)) (Equiv.swap 0 1) x) {y} := by
    change (((2⁻¹ : ℝ≥0∞) • Measure.dirac (foldedTarget p qMod x) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (relabelFoldedTarget (1 : Equiv.Perm (ZMod p))
        (Equiv.swap (0 : ZMod qMod) 1) x) : Measure (ZMod qMod)) {y}) = _
    simp [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [hk1, hk2, hkm, mul_add]
  ring

/-- **`Problems.UntestableCert` at `AccessModel.samples` (`tv_slack = 0`, `n = 1`)** for
`Sampling.IID` vs `Sampling.MixtureOfIID` on Task 2 (`BatchSetup`), witnessing two folded setups
with identical 1-sample observation laws where one is IID and the other is a non-IID mixture of
two distinct folded data laws. -/
def foldedMod_iid_vs_mixture_untestableCert_samples {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hq : Nat.Prime qMod) :
    UntestableCert
      (BatchSetup (ZMod p × ZMod p) (ZMod qMod) (ZMod qMod)
        (ZMod p × ZMod p → ZMod qMod) (ZMod p × ZMod p → ZMod qMod) 1)
      (Fin 1 → (ZMod p × ZMod p) × ZMod qMod)
      {s | Sampling.IID s.world.dataLaw s.sampling} where
  access := .samples
  obsLaw := fun s => s.sampling
  witnessIn :=
    { world :=
        { population := uniformOn (Set.univ : Set (ZMod p × ZMod p))
          task := foldedTwoPointKernel p qMod }
      sampling := sampleLaw ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ
        foldedTwoPointKernel p qMod) 1
      model := fun f x => f x
      algorithm := constantBatchAlgorithm (foldedTarget p qMod)
      loss := (LossAtom.zeroOne (ZMod qMod)).evalEReal }
  witnessOut :=
    { (foldedIIDWitnessSetup p qMod 1 1 1) with
      sampling := (foldedMixMeasure p qMod).bind (fun ρ => sampleLaw ρ 1) }
  mem_in := rfl
  not_mem_out := fun hiid => by
    change (foldedMixMeasure p qMod).bind (fun ρ => sampleLaw ρ 1) =
      sampleLaw (foldedIIDWitnessSetup p qMod 1 1 1).world.dataLaw 1 at hiid
    rw [folded_mix_bind_eq_sampleLaw_one] at hiid
    have hprob1 : IsProbabilityMeasure (foldedIIDWitnessSetup p qMod 1 1 1).world.dataLaw := by
      change IsProbabilityMeasure
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask 1 1)
      infer_instance
    have hprobM : IsProbabilityMeasure
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ foldedTwoPointKernel p qMod) :=
      inferInstance
    let g0 : Fin 1 → (ZMod p × ZMod p) × ZMod qMod := fun _ => ((0, 0), (1 : ZMod qMod))
    have hEq := congrArg (fun μ : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod qMod) => μ {g0}) hiid
    rw [sampleLaw_one_singleton, sampleLaw_one_singleton] at hEq
    change (uniformOn Set.univ ⊗ₘ foldedTwoPointKernel p qMod) {((0, 0), (1 : ZMod qMod))} =
      (uniformOn Set.univ ⊗ₘ relabelFoldedTask 1 1) {((0, 0), (1 : ZMod qMod))} at hEq
    rw [compProd_singleton_finite, compProd_singleton_finite] at hEq
    have h01 : (0 : ZMod qMod) ≠ 1 := by
      intro h
      have h2q : 2 ≤ qMod := hq.two_le
      have hv := congrArg ZMod.val h
      have hv1 : ((1 : ℕ) : ZMod qMod).val = 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [ZMod.val_zero] at hv
      simp only [Nat.cast_one] at hv1
      omega
    have hf1 : foldedTarget p qMod (0, 0) = 0 := by
      simp [foldedTarget, addTarget, foldMod]
    have hf2 : relabelFoldedTarget (p := p) (qMod := qMod)
        (1 : Equiv.Perm (ZMod p)) (Equiv.swap (0 : ZMod qMod) 1) (0, 0) = 1 := by
      change Equiv.swap (0 : ZMod qMod) 1 (foldedTarget p qMod (0, 0)) = 1
      rw [hf1]
      simp
    have hrhs : relabelFoldedTask (p := p) (qMod := qMod) 1 1 (0, 0) {(1 : ZMod qMod)} = 0 := by
      simp [relabelFoldedTask, Kernel.deterministic_apply, relabelFoldedTarget_one, hf1,
        Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm h01]
    have hlhs : foldedTwoPointKernel p qMod (0, 0) {(1 : ZMod qMod)} = (2⁻¹ : ℝ≥0∞) := by
      change (((2⁻¹ : ℝ≥0∞) • Measure.dirac (foldedTarget p qMod (0, 0)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (relabelFoldedTarget (1 : Equiv.Perm (ZMod p))
          (Equiv.swap (0 : ZMod qMod) 1) (0, 0)) : Measure (ZMod qMod)) {1}) = _
      simp [hf1, hf2, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm h01]
    rw [hlhs, hrhs, mul_zero] at hEq
    have hunif_ne : uniformOn (Set.univ : Set (ZMod p × ZMod p)) {(0, 0)} ≠ 0 := by
      rw [uniformOn_univ, Measure.count_singleton]
      exact ENNReal.div_ne_zero.mpr ⟨by norm_num, ENNReal.natCast_ne_top _⟩
    have h2_ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
    exact mul_ne_zero hunif_ne h2_ne hEq
  tv_slack := 0
  indistinguishable := by
    change Metrics.tvDist
      (sampleLaw ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ
        foldedTwoPointKernel p qMod) 1)
      ((foldedMixMeasure p qMod).bind (fun ρ => sampleLaw ρ 1)) ≤ 0
    rw [folded_mix_bind_eq_sampleLaw_one, Metrics.tvDist_self]

/-- `Sampling.IID` is `Problems.IsUntestableAt .samples` with TV slack `0` on Task-2 `BatchSetup`s
at `n = 1`. -/
theorem foldedMod_iid_isUntestable_samples {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hq : Nat.Prime qMod) :
    IsUntestableAt .samples
      ({s : BatchSetup (ZMod p × ZMod p) (ZMod qMod) (ZMod qMod)
        (ZMod p × ZMod p → ZMod qMod) (ZMod p × ZMod p → ZMod qMod) 1 |
          Sampling.IID s.world.dataLaw s.sampling}) 0 :=
  ⟨Fin 1 → (ZMod p × ZMod p) × ZMod qMod, inferInstance,
    foldedMod_iid_vs_mixture_untestableCert_samples hq, le_rfl, le_rfl⟩

end IIDVsMixtureUntestableCert

/-- **Combined white-box checkable & sample-access untestable boundaries for Task 2**:
pairs exact zero-error white-box certification of sequentially composed `Objects.Architecture.Arch`
budgets, TorchLean SGD updates, and Task-2 `Bounded01` loss with the sample-access impossibility
of separating `Sampling.IID` from `Sampling.MixtureOfIID` on `foldedWitnessSetup`. -/
theorem foldedMod_whitebox_and_untestable_boundaries
    {p qMod n : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    {Θ : Type*} {ps₁ ps₂ : List Shape} {σ τ ρ s : Shape}
    (t₁ : Arch ps₁ [σ] [τ])
    (t₂ : Arch ps₂ [τ] [ρ])
    (model : Θ → Tensor ℝ σ → Tensor ℝ ρ)
    (harch : Architecture.ArchitectureIs (Arch.seq t₁ t₂) model)
    (k w B₁ B₂ : ℕ)
    (hchk : (foldedComposedArchWhiteBoxCert k w B₁ B₂).check (t₁, t₂) = true)
    (state : Optim.SGD.State ℝ s)
    (parameters gradients : Tensor ℝ s)
    {M : Measure (Measure ((ZMod p × ZMod p) × ZMod qMod))} [IsProbabilityMeasure M]
    {S : BatchSampling (ZMod p × ZMod p) (ZMod qMod) n}
    (hM : ∀ᵐ μ ∂M, μ ∈ foldedSettingDataLaws p qMod n)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → (ZMod p × ZMod p) × ZMod qMod) → ℝ≥0∞}
    (hφ : Measurable φ) {α : ℝ≥0∞}
    (hLevel : ∀ (σ_in : Equiv.Perm (ZMod p)) (σ_out : Equiv.Perm (ZMod qMod)),
      (∫⁻ d, φ d ∂sampleLaw (foldedWitnessSetup p qMod σ_in σ_out n).world.dataLaw n) ≤ α) :
    (Architecture.DepthLE k (Arch.seq t₁ t₂) model ∧
     Architecture.WidthLE w (Arch.seq t₁ t₂) model ∧
     Arch.numParams (ps₁ ++ ps₂) ≤ B₁ + B₂ ∧
     (Optim.SGD.update state parameters gradients).parameters =
       Optim.GD.step state.learningRate (fun _ => gradients) parameters ∧
     Objective.Bounded01 (foldedWitnessSetup p qMod π_in π_out n).loss) ∧
    (∫⁻ d, φ d ∂S) ≤ α :=
  ⟨foldedMod_composed_arch_whitebox_checkable π_in π_out t₁ t₂ model harch k w B₁ B₂ hchk
      state parameters gradients,
   foldedMod_iid_vs_mixture_untestable hM hS hφ hLevel⟩

end Boundaries

/-! ## Section 6: `TheoremFamily` Exports & Kernel-Checked Intra-Slice `Dominates` -/

section FamiliesAndDominance

/-- `TheoremFamily` for full-table folded modular addition localization on `Objects.Setup`. -/
def foldedModLocate_theoremFamily {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p)
    {O Θ U T D : Type*} [Zero T] [MeasurableSpace U] [MeasurableSpace D]
    (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup (ZMod p × ZMod p) (ZMod qMod) O Θ U T D) :=
  locateNear_theoremFamily foldedStructuralCheck (foldedHypothesisClass p qMod)
    ((p ^ 3 : ℕ) : ℝ≥0∞) (foldedModTester_localToGlobal hp hq hqp)
    (fun _ => (Set.toFinite _).measurableSet) τ t ht m

/-- `TheoremFamily` for sharp (`c = 1 / 2`) dimension-free commutativity `LocalToGlobal` on
`ZMod p × ZMod p → ZMod qMod`. -/
def foldedComm_half_theoremFamily (p qMod : ℕ) [NeZero p] :
    TheoremFamily (ZMod p × ZMod p → ZMod qMod) where
  region := Set.univ
  conclusion := fun f =>
    distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (foldedSymmetricClass p qMod) ≤
      ENNReal.ofReal (1 / 2) *
        rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) foldedCommCheck f
  family := .bridge
  signature :=
    { observable := .bridgeTestability
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun f _ => foldedCommCheck_localToGlobal_half f

/-- `TheoremFamily` for constant (`c = 1`) commutativity `LocalToGlobal` on
`ZMod p × ZMod p → ZMod qMod`. -/
def foldedComm_const_theoremFamily (p qMod : ℕ) [NeZero p] :
    TheoremFamily (ZMod p × ZMod p → ZMod qMod) where
  region := Set.univ
  conclusion := fun f =>
    distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f (foldedSymmetricClass p qMod) ≤
      1 * rej (uniformOn (Set.univ : Set (ZMod p × ZMod p))) foldedCommCheck f
  family := .bridge
  signature :=
    { observable := .bridgeTestability
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun f _ => foldedCommCheck_localToGlobal_const f

/-- **Kernel-checked `Problems.Dominates`**: sharp `foldedCommCheck_localToGlobal_half` (`c = 1 / 2`)
dominates `foldedCommCheck_localToGlobal_const` (`c = 1`). -/
theorem foldedComm_half_dominates_const (p qMod : ℕ) [NeZero p] :
    Dominates
      (foldedComm_half_theoremFamily p qMod).toClaimSpec
      (foldedComm_const_theoremFamily p qMod).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun f _ h => h.trans (mul_le_mul_of_nonneg_right ?_ (zero_le))⟩
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 1 := ENNReal.ofReal_one

/-- `TheoremFamily` recording composite `Sampling.IID` vs `Sampling.MixtureOfIID` undetectability
on folded modular addition `BatchSetup`s at sample size `n`. -/
def foldedMod_iid_vs_mixture_theoremFamily (p qMod n : ℕ) [NeZero p] [NeZero qMod]
    {O Θ U : Type*} [MeasurableSpace U]
    (φ : (Fin n → (ZMod p × ZMod p) × ZMod qMod) → ℝ≥0∞) (hφ : Measurable φ) (α : ℝ≥0∞)
    (hLevel : ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
      (∫⁻ d, φ d ∂sampleLaw (foldedWitnessSetup p qMod π_in π_out n).world.dataLaw n) ≤ α) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod qMod) O Θ U n) where
  region := Region.ofSampling (fun S =>
    ∃ M : Measure (Measure ((ZMod p × ZMod p) × ZMod qMod)),
      IsProbabilityMeasure M ∧
      (∀ᵐ ρ ∂M, ρ ∈ foldedSettingDataLaws p qMod n) ∧
      Sampling.MixtureOfIID M S)
  conclusion := fun s => (∫⁻ d, φ d ∂s.sampling) ≤ α
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hs => by
    obtain ⟨M, _, hM, hS⟩ := hs
    exact foldedMod_iid_vs_mixture_untestable hM hS hφ hLevel

end FamiliesAndDominance

end OpenTheory.Theorems.Instances.ModArith.Bridge.FoldedModTester
