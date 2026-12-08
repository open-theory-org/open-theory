import Assumptions.Instances.ModArith
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Foundations.Probability.BinomialTail
import Foundations.Probability.ChernoffWitness
import Foundations.Probability.Hypergeometric
import Foundations.Probability.TotalVariation
import Theorems.Generalization.WithoutReplacement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sampling Regimes, Orbit–Stabilizer Geometry & Minimax Risk Bounds for Folded Modular Addition

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.FoldedModAdd`) grounds the complete algebraic,
combinatorial, four-regime sampling, and algorithm-independent minimax theory for two-stage folded
modular addition `relabelFoldedTarget π_in π_out (a, b) =
π_out (foldedTarget p q (π_in.symm a, π_in.symm b))` (primes `q < p`) directly onto the Stage 2/3
canonical spine (`Assumptions.Instances.ModArith`, `Objects.BatchSetup`, `Assumptions.Lattice`,
`Assumptions.World.{Population,Task,Sampling}`, `Problems.{Taxonomy,Guarantees,Dominance}`,
`Foundations.Probability.{BinomialTail,ChernoffWitness,Hypergeometric,TotalVariation}`, and
`Theorems.Generalization.WithoutReplacement`) with ZERO legacy imports:

0. **Section 0 (Algebraic, Carry-Seam & Orbit–Stabilizer Foundation):** prime non-divisibility
   `not_dvd_of_prime_lt`, exact stage-2 and row fiber counts (`card_foldMod_fiber`,
   `card_relabelFoldedTarget_row_fiber`), carry-seam reflections (`seamFlipIn`, `seamFlipOut`),
   exact row-agreement spectrum (`card_foldMod_shift_agree`,
   `card_foldMod_shift_agree_eq_sub_iff`), exact order-2 stabilizer & orbit–stabilizer equivalence
   (`relabelFoldedTarget_eq_self_iff`, `relabelFoldedTarget_eq_iff`), and exact prime class
   cardinality `Nat.card (foldedHypothesisClass p q) = (p! * q!) / 2`
   (`card_foldedHypothesisClass_le`, `card_foldedHypothesisClass_prime`).
1. **Section 1 (Disagreement Geometry):** metric, symmetry, triangle, and `(π_in, π_out)`-conjugation
   invariance of `foldedDisagreeCount` / `foldedDisagreeFrac`; exact input-touch-set cardinalities
   (`2p - 1` single, `2` pairwise overlap, `4p - 4` union); tight transposition-neighbor bounds
   `2 * q ≤ foldedDisagreeCount ≤ 4 * p` (so `2q / p² ≤ foldedDisagreeFrac ≤ 4 / p`) for all primes
   `q < p` with `5 ≤ p`; universal distinctness `2 ≤ foldedDisagreeCount f g` on
   `foldedHypothesisClass p q`; and class size bound `Nat.card (foldedHypothesisClass p q) ≤ p^p * q^q`.
2. **Section 2 (Regime 1 — `Sampling.WithoutReplacement` / `Sampling.GuardedWithoutReplacement`):**
   `foldedWithoutReplacementLaw`, hypergeometric & exponential finite-class uniform bounds, PAC
   bound + concrete non-vacuous `(p = 17, q = 3)` witness, conditional exact-recovery bound with
   honest global-`Δ` vacuity contrast (`folded_min_separation_le_four_div_p`,
   `foldedDisagreeCount_inputSwap_zero_q_le`, `folded_min_separation_le_four_q_div_sq`,
   `folded_naive_wor_exact_recovery_vacuous`), and matching `Ω(p log p)` missing-symbol lower bound
   (`n ≤ (p / 16) * log p`).
3. **Section 3 (Regime 2 — `Sampling.IID`):** `foldedIidExampleLaw`, `foldedIidDatasetLaw`, exact
   single-hypothesis survival, weak & strict dominance of without-replacement over IID survival,
   uniform & exact-recovery bounds, and matching `Ω(p log p)` missing-symbol lower bound
   (`n ≤ (p / 8) * log p`).
4. **Section 4 (Regime 3 — `Sampling.Contaminated` / `Sampling.GuardedContaminated`):** `n * ε`
   dataset TV bound (directly via `Foundations.Probability.tvDist_pi_huber_le`), robust
   min-Hamming-error recovery upper bound for `ε ≤ Δ / 6` at
   `n = O((p log p + q log q + log (1 / δ)) / Δ)`, and matching `leCam_two_point_tv` breakdown
   lower bound at `ε ≥ 4 / p` forcing exact-recovery error `≥ 1 / 2` and expected 0-1 risk
   `≥ q / p²`.
5. **Section 5 (Regime 4 — `Sampling.SelectionBiased` / `Sampling.GuardedSelectionBiased`):**
   effective-sample-size `1 / c` recovery upper bound under bounded-below weights and matching
   blind-spot vanishing-weight lower bound forcing `tvDist = 0`, exact-recovery error `≥ 1 / 2`,
   and expected 0-1 risk `≥ q / p²`.
6. **Section 6 (Algorithm-Independent Minimax 0-1 Risk Lifts):** two-point `leCam_two_point_tv`
   minimax risk lower bounds and full `Ω(p log p)` absent-token involution symmetrization minimax
   exact-recovery (`≥ 1 / 4`) and expected 0-1 risk (`≥ q / (2 * p²)`) lower bounds under both
   `Sampling.IID` and `Sampling.WithoutReplacement`.
7. **Section 7 (`Objects.BatchSetup` Grounding, `Problems.TheoremFamily` & `Problems.Dominates`):**
   first-class `TheoremFamily` records grounded on `foldedRegion`, `foldedIIDRegion`,
   `foldedContaminatedRegion`, and `foldedSelectionBiasedRegion` with kernel-checked `Dominates`
   edges (hypergeometric ⪰ exponential ⪰ PAC on `foldedRegion`; WoR hypergeometric survival ⪰ IID
   rate ⪰ exponential rate; unified WoR ∪ IID ⪰ both regimes; selection-biased at `c = 1` ⪰ IID;
   log-class-size contaminated recovery ⪰ `p log p + q log q` bound) and Tier-A non-vacuity
   witnesses inherited from `foldedRegion_wellPosedWitnessed` and
   `foldedIIDRegion_wellPosedWitnessed`. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.BinomialTail OpenTheory.ChernoffWitness
open OpenTheory.Foundations.Probability
open OpenTheory.Foundations.Probability.Hypergeometric
open OpenTheory.Probability
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.WithoutReplacement
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.FoldedModAdd

/-! ## Section 0: Algebraic, Carry-Seam & Orbit–Stabilizer Foundation -/

section AlgebraicFoundation

variable (p q : ℕ) [NeZero p] [NeZero q]

omit [NeZero p] [NeZero q] in
/-- Distinct primes `q < p` satisfy `¬ (q ∣ p)`. -/
theorem not_dvd_of_prime_lt (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    ¬ (q ∣ p) := by
  intro hdvd
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
  · exact hq.ne_one h1
  · exact Nat.ne_of_lt hqp hself

/-- **Exact stage-2 fiber cardinality:** for every `p, q > 0` and `y : ZMod q`, the fiber of
`foldMod p q` over `y` has exact cardinality `p / q + (if y.val < p % q then 1 else 0)`. -/
theorem card_foldMod_fiber (y : ZMod q) :
    (Finset.univ.filter (fun s : ZMod p => foldMod p q s = y)).card =
      p / q + if y.val < p % q then 1 else 0 := by
  have hqpos : 0 < q := NeZero.pos q
  have hy_lt : y.val < q := ZMod.val_lt y
  have hdivmod : q * (p / q) + p % q = p := Nat.div_add_mod p q
  let k : ℕ := p / q + if y.val < p % q then 1 else 0
  have hbound : ∀ j : Fin k, j.val * q + y.val < p := by
    intro j
    by_cases hlt : y.val < p % q
    · have hj : j.val < p / q + 1 := by simpa [k, hlt] using j.isLt
      by_cases heq : j.val = p / q
      · rw [heq]; nlinarith
      · have hj' : j.val + 1 ≤ p / q := by omega
        have hmul : (j.val + 1) * q ≤ (p / q) * q := Nat.mul_le_mul_right q hj'
        have hmul' : j.val * q + q ≤ q * (p / q) := by linarith
        omega
    · have hj : j.val < p / q := by simpa [k, hlt] using j.isLt
      have hj' : j.val + 1 ≤ p / q := by omega
      have hmul : (j.val + 1) * q ≤ (p / q) * q := Nat.mul_le_mul_right q hj'
      have hmul' : j.val * q + q ≤ q * (p / q) := by linarith
      omega
  have hcard_k : (Finset.univ : Finset (Fin k)).card = k := by
    rw [Finset.card_univ, Fintype.card_fin]
  change (Finset.univ.filter (fun s : ZMod p => foldMod p q s = y)).card = k
  rw [← hcard_k]
  symm
  refine Finset.card_bij (fun (j : Fin k) _ => ((j.val * q + y.val : ℕ) : ZMod p)) ?_ ?_ ?_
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
    have hmul : j₁.val * q = j₂.val * q := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqpos hmul)
  · intro s hs
    rw [Finset.mem_filter] at hs
    have hmod : s.val % q = y.val := by
      have h1 := congrArg ZMod.val hs.2
      unfold foldMod at h1
      rwa [ZMod.val_natCast] at h1
    have hs_decomp : (s.val / q) * q + y.val = s.val := by
      rw [← hmod, mul_comm]
      exact Nat.div_add_mod s.val q
    have hs_lt : s.val < p := ZMod.val_lt s
    have hjk : s.val / q < k := by
      by_cases hlt : y.val < p % q
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have h1 : p / q + 1 ≤ s.val / q := by omega
        have h2 : p % q < q := Nat.mod_lt p hqpos
        have hmul : (p / q + 1) * q ≤ (s.val / q) * q := Nat.mul_le_mul_right q h1
        linarith
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have h1 : p / q ≤ s.val / q := by omega
        have hmul : (p / q) * q ≤ (s.val / q) * q := Nat.mul_le_mul_right q h1
        linarith
    refine ⟨⟨s.val / q, hjk⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hs_decomp, ZMod.natCast_zmod_val]

/-- **Exact row fiber cardinality for `foldedTarget p q`:** every row is a cyclic shift of
`foldMod p q` and has the exact same unbalanced fiber histogram. -/
theorem card_foldedTarget_row_fiber (a : ZMod p) (y : ZMod q) :
    (Finset.univ.filter (fun b : ZMod p => foldedTarget p q (a, b) = y)).card =
      p / q + if y.val < p % q then 1 else 0 := by
  rw [← card_foldMod_fiber p q y]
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

/-- Exact row fiber cardinality for any relabelled target `relabelFoldedTarget π_in π_out`. -/
theorem card_relabelFoldedTarget_row_fiber
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a : ZMod p) (y : ZMod q) :
    (Finset.univ.filter (fun b : ZMod p => relabelFoldedTarget π_in π_out (a, b) = y)).card =
      p / q + if (π_out.symm y).val < p % q then 1 else 0 := by
  rw [← card_foldedTarget_row_fiber p q (π_in.symm a) (π_out.symm y)]
  refine Finset.card_bij (fun b _ => π_in.symm b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := congrArg π_out.symm hb.2
    simpa [relabelFoldedTarget] using h1
  · intro b₁ _ b₂ _ h
    exact π_in.symm.injective h
  · intro b' hb'
    rw [Finset.mem_filter] at hb'
    refine ⟨π_in b', ?_, π_in.symm_apply_apply b'⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [relabelFoldedTarget, hb'.2]

omit q [NeZero p] [NeZero q] in
/-- The carry-seam input reflection `x ↦ ((p - 1) / 2 : ZMod p) - x` on `ZMod p`. -/
def seamFlipIn : Equiv.Perm (ZMod p) where
  toFun x := (((p - 1) / 2 : ℕ) : ZMod p) - x
  invFun x := (((p - 1) / 2 : ℕ) : ZMod p) - x
  left_inv x := by dsimp only; ring
  right_inv x := by dsimp only; ring

omit [NeZero p] [NeZero q] in
/-- The carry-seam output reflection `y ↦ ((p - 1 : ℕ) : ZMod q) - y` on `ZMod q`. -/
def seamFlipOut : Equiv.Perm (ZMod q) where
  toFun y := ((p - 1 : ℕ) : ZMod q) - y
  invFun y := ((p - 1 : ℕ) : ZMod q) - y
  left_inv y := by dsimp only; ring
  right_inv y := by dsimp only; ring

omit q [NeZero p] [NeZero q] in
@[simp] theorem seamFlipIn_apply (x : ZMod p) :
    seamFlipIn p x = (((p - 1) / 2 : ℕ) : ZMod p) - x := rfl

omit q [NeZero p] [NeZero q] in
@[simp] theorem seamFlipIn_symm :
    (seamFlipIn p).symm = seamFlipIn p := rfl

omit [NeZero p] [NeZero q] in
@[simp] theorem seamFlipOut_apply (y : ZMod q) :
    seamFlipOut p q y = ((p - 1 : ℕ) : ZMod q) - y := rfl

omit [NeZero p] [NeZero q] in
@[simp] theorem seamFlipOut_symm :
    (seamFlipOut p q).symm = seamFlipOut p q := rfl

omit q [NeZero p] [NeZero q] in
theorem seamFlipIn_mul_self :
    seamFlipIn p * seamFlipIn p = 1 := by
  ext x
  simp [Equiv.Perm.mul_apply]

omit [NeZero p] [NeZero q] in
theorem seamFlipOut_mul_self :
    seamFlipOut p q * seamFlipOut p q = 1 := by
  ext y
  simp [Equiv.Perm.mul_apply]

omit q [NeZero p] [NeZero q] in
theorem seamFlipIn_ne_one (hp : 3 ≤ p) :
    seamFlipIn p ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (ZMod p) => σ 0) h
  simp only [seamFlipIn_apply, sub_zero, Equiv.Perm.one_apply] at h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- Reversing the canonical interval `[0, p - 1]` via `s ↦ -1 - s` commutes with `foldMod p q`
into `seamFlipOut p q`. -/
theorem foldMod_neg_one_sub (s : ZMod p) :
    foldMod p q (-1 - s) = seamFlipOut p q (foldMod p q s) := by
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
  rw [hval, seamFlipOut_apply]
  have hle : s.val ≤ p - 1 := by omega
  rw [Nat.cast_sub hle]

/-- **Exact surviving order-2 symmetry:** for every odd `p` (in particular every prime `p > q`),
the carry-seam reflection `(seamFlipIn p, seamFlipOut p q)` stabilizes `foldedTarget p q`. -/
theorem relabelFoldedTarget_seamFlip (hodd : Odd p) :
    relabelFoldedTarget (seamFlipIn p) (seamFlipOut p q) = foldedTarget p q := by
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
  have hsum : seamFlipIn (2 * m + 1) a + seamFlipIn (2 * m + 1) b = -1 - (a + b) := by
    simp only [seamFlipIn_apply]
    calc (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) - a +
          ((((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) - b)
        = ((((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1)) +
            (((2 * m + 1 - 1) / 2 : ℕ) : ZMod (2 * m + 1))) - (a + b) := by ring
      _ = -1 - (a + b) := by rw [h2c]
  simp only [relabelFoldedTarget, foldedTarget, addTarget, seamFlipIn_symm, hsum]
  rw [foldMod_neg_one_sub]
  simp [seamFlipOut_apply]

/-- Helper characterization of point-wise shift agreement `foldMod p q (s + d) = foldMod p q s`. -/
private theorem foldMod_add_eq_iff (s d : ZMod p) :
    foldMod p q (s + d) = foldMod p q s ↔
      (s.val + d.val < p ∧ q ∣ d.val) ∨ (p ≤ s.val + d.val ∧ q ∣ (p - d.val)) := by
  have hs_lt : s.val < p := ZMod.val_lt s
  have hd_lt : d.val < p := ZMod.val_lt d
  by_cases hlt : s.val + d.val < p
  · have hval : (s + d).val = s.val + d.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    have hiff : foldMod p q (s + d) = foldMod p q s ↔ q ∣ d.val := by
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
    have hiff : foldMod p q (s + d) = foldMod p q s ↔ q ∣ (p - d.val) := by
      unfold foldMod
      rw [hval]
      have hnat : (s.val + d.val - p) + (p - d.val) = s.val := by omega
      have hcast : ((s.val + d.val - p : ℕ) : ZMod q) + ((p - d.val : ℕ) : ZMod q) =
          (s.val : ZMod q) := by
        calc ((s.val + d.val - p : ℕ) : ZMod q) + ((p - d.val : ℕ) : ZMod q)
            = (((s.val + d.val - p) + (p - d.val) : ℕ) : ZMod q) := by push_cast; rfl
          _ = (s.val : ZMod q) := by rw [hnat]
      rw [← hcast, left_eq_add, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h; exact Or.inr ⟨hge, hiff.mp h⟩
    · rintro (⟨hlt', _⟩ | ⟨_, hdvd⟩)
      · omega
      · exact hiff.mpr hdvd

omit q [NeZero q] in
private theorem card_zmod_val_lt {m : ℕ} (hm : m ≤ p) :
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

omit q [NeZero q] in
private theorem card_zmod_val_ge {m : ℕ} (hm : m ≤ p) :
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

/-- **Exact row-agreement spectrum of `foldMod p q`:** when `¬ (q ∣ p)`, the number of positions
`s : ZMod p` where `foldMod p q (s + d) = foldMod p q s` equals `p` for `d = 0`, `p - d.val` when
`d ≠ 0` and `q ∣ d.val`, `d.val` when `d ≠ 0` and `q ∣ (p - d.val)`, and `0` otherwise. -/
theorem card_foldMod_shift_agree (hndvd : ¬ (q ∣ p)) (d : ZMod p) :
    (Finset.univ.filter (fun s : ZMod p => foldMod p q (s + d) = foldMod p q s)).card =
      if d = 0 then p
      else if q ∣ d.val then p - d.val
      else if q ∣ (p - d.val) then d.val
      else 0 := by
  have hd_lt : d.val < p := ZMod.val_lt d
  by_cases hd0 : d = 0
  · subst hd0
    simp [ZMod.card]
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 => hd0 ((ZMod.val_eq_zero d).mp h0))
    by_cases h1 : q ∣ d.val
    · have h2 : ¬ (q ∣ (p - d.val)) := by
        intro h2'
        apply hndvd
        rw [← Nat.sub_add_cancel (le_of_lt hd_lt)]
        exact Nat.dvd_add h2' h1
      simp only [h1, ↓reduceIte]
      have hset : Finset.univ.filter (fun s : ZMod p => foldMod p q (s + d) = foldMod p q s) =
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
      by_cases h2 : q ∣ (p - d.val)
      · simp only [h2, ↓reduceIte]
        have hset : Finset.univ.filter (fun s : ZMod p => foldMod p q (s + d) = foldMod p q s) =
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

/-- **Exact peak off-diagonal agreement:** for primes `q < p`, the maximum off-diagonal row
agreement `p - q` occurs if and only if the shift is `d = (q : ZMod p)` or `d = -(q : ZMod p)`. -/
theorem card_foldMod_shift_agree_eq_sub_iff
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (d : ZMod p) :
    (Finset.univ.filter (fun s : ZMod p => foldMod p q (s + d) = foldMod p q s)).card = p - q ↔
      d = (q : ZMod p) ∨ d = -(q : ZMod p) := by
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have hqpos : 0 < q := hq.pos
  have hd_lt : d.val < p := ZMod.val_lt d
  have hq_val : ((q : ZMod p)).val = q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  have hnegq_eq : (-(q : ZMod p)) = ((p - q : ℕ) : ZMod p) := by
    have h0 : ((p - q : ℕ) : ZMod p) + (q : ZMod p) = 0 := by
      calc ((p - q : ℕ) : ZMod p) + (q : ZMod p)
          = ((p - q + q : ℕ) : ZMod p) := by push_cast; rfl
        _ = (p : ZMod p) := by rw [Nat.sub_add_cancel (le_of_lt hqp)]
        _ = 0 := ZMod.natCast_self p
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hnegq_val : (-(q : ZMod p)).val = p - q := by
    rw [hnegq_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [card_foldMod_shift_agree p q hndvd d]
  constructor
  · intro heq
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte] at heq; omega
    · simp only [hd0, ↓reduceIte] at heq
      by_cases h1 : q ∣ d.val
      · simp only [h1, ↓reduceIte] at heq
        have hdv : d.val = q := by omega
        left
        apply ZMod.val_injective p
        rw [hdv, hq_val]
      · simp only [h1, ↓reduceIte] at heq
        by_cases h2 : q ∣ (p - d.val)
        · simp only [h2, ↓reduceIte] at heq
          right
          apply ZMod.val_injective p
          rw [heq, hnegq_val]
        · simp only [h2, ↓reduceIte] at heq
          omega
  · rintro (rfl | rfl)
    · have hne0 : (q : ZMod p) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [hq_val, ZMod.val_zero] at this
        omega
      simp only [hne0, ↓reduceIte, hq_val, dvd_refl]
    · have hne0 : -(q : ZMod p) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [hnegq_val, ZMod.val_zero] at this
        omega
      have hndvd_sub : ¬ (q ∣ (p - q)) := by
        intro hsub
        apply hndvd
        rw [← Nat.sub_add_cancel (le_of_lt hqp)]
        exact Nat.dvd_add hsub (dvd_refl q)
      have hsubself : q ∣ p - (p - q) := by
        rw [Nat.sub_sub_self (le_of_lt hqp)]
      simp only [hne0, ↓reduceIte, hnegq_val, hndvd_sub, hsubself]

/-- Shift-invariance rigidity lemma: for primes `q < p`, if a bijection `ψ : Equiv.Perm (ZMod q)`
intertwines `foldMod p q` with its translate `s ↦ foldMod p q (s + d)`, then `d = 0` and `ψ = 1`. -/
private theorem foldMod_translate_rigidity
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (ψ : Equiv.Perm (ZMod q)) (d : ZMod p)
    (h : ∀ s : ZMod p, ψ (foldMod p q s) = foldMod p q (s + d)) :
    d = 0 ∧ ψ = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have h2q : 2 ≤ q := hq.two_le
  have hq_val : ((q : ZMod p)).val = q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  let B : Set (ZMod p) := {s | foldMod p q (s + (q : ZMod p)) = foldMod p q s}
  have h0B : (0 : ZMod p) ∈ B := by
    show foldMod p q (0 + (q : ZMod p)) = foldMod p q 0
    rw [zero_add]
    unfold foldMod
    rw [hq_val, ZMod.val_zero, Nat.cast_zero, ZMod.natCast_self]
  have hpm1_notB : ((p - 1 : ℕ) : ZMod p) ∉ B := by
    intro hmem
    have hiff := (foldMod_add_eq_iff p q ((p - 1 : ℕ) : ZMod p) (q : ZMod p)).mp hmem
    have hv1 : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv1, hq_val] at hiff
    rcases hiff with ⟨hlt, _⟩ | ⟨_, hdvd_sub⟩
    · omega
    · apply hndvd
      rw [← Nat.sub_add_cancel (le_of_lt hqp)]
      exact Nat.dvd_add hdvd_sub (dvd_refl q)
  have hshiftB : ∀ s : ZMod p, s + d ∈ B ↔ s ∈ B := by
    intro s
    show foldMod p q (s + d + (q : ZMod p)) = foldMod p q (s + d) ↔
      foldMod p q (s + (q : ZMod p)) = foldMod p q s
    have h1 : s + d + (q : ZMod p) = (s + (q : ZMod p)) + d := by ring
    rw [h1, ← h (s + (q : ZMod p)), ← h s]
    exact ψ.injective.eq_iff
  have hd0 : d = 0 := by
    by_contra hdne
    have hmulB : ∀ k : ℕ, ((k : ZMod p) * d) ∈ B := by
      intro k
      induction k with
      | zero => simpa using h0B
      | succ k ih =>
        have hstep : ((k + 1 : ℕ) : ZMod p) * d = (k : ZMod p) * d + d := by
          push_cast; ring
        rw [hstep]
        exact (hshiftB _).mpr ih
    let z : ZMod p := ((p - 1 : ℕ) : ZMod p) * d⁻¹
    have hz : ((z.val : ℕ) : ZMod p) * d = ((p - 1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [z]
      rw [mul_assoc, inv_mul_cancel₀ hdne, mul_one]
    exact hpm1_notB (hz ▸ hmulB z.val)
  refine ⟨hd0, Equiv.ext fun y => ?_⟩
  obtain ⟨s, rfl⟩ := foldMod_surjective_of_le p q (le_of_lt hqp) y
  simpa [hd0] using h s

/-- **Core rigidity lemma for primes `q < p`:** any `(φ, ψ)` satisfying
`∀ x y, ψ (foldMod p q (x + y)) = foldMod p q (φ x + φ y)` must be either `(1, 1)` or
`(seamFlipIn p, seamFlipOut p q)`. -/
private theorem foldMod_intertwine_eq_one_or_seamFlip
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (φ : Equiv.Perm (ZMod p)) (ψ : Equiv.Perm (ZMod q))
    (h : ∀ x y : ZMod p, ψ (foldMod p q (x + y)) = foldMod p q (φ x + φ y)) :
    (φ = 1 ∧ ψ = 1) ∨ (φ = seamFlipIn p ∧ ψ = seamFlipOut p q) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2q : 2 ≤ q := hq.two_le
  have h3p : 3 ≤ p := by omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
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
  have hagree : ∀ x₁ x₂ : ZMod p,
      (Finset.univ.filter (fun s : ZMod p =>
          foldMod p q (s + (φ x₁ - φ x₂)) = foldMod p q s)).card =
        (Finset.univ.filter (fun s : ZMod p =>
          foldMod p q (s + (x₁ - x₂)) = foldMod p q s)).card := by
    intro x₁ x₂
    have h1 : (Finset.univ.filter (fun s : ZMod p =>
          foldMod p q (s + (x₁ - x₂)) = foldMod p q s)).card =
        (Finset.univ.filter (fun y : ZMod p =>
          foldMod p q (x₁ + y) = foldMod p q (x₂ + y))).card := by
      refine Finset.card_bij (fun s _ => s - x₂) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have ha : x₁ + (s - x₂) = s + (x₁ - x₂) := by ring
        have hb : x₂ + (s - x₂) = s := by ring
        rw [ha, hb]
        exact hs.2
      · intro s₁ _ s₂ _ heq
        exact sub_left_inj.mp heq
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨x₂ + y, ?_, by ring⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have ha : x₂ + y + (x₁ - x₂) = x₁ + y := by ring
        rw [ha]
        exact hy.2
    have h2 : (Finset.univ.filter (fun y : ZMod p =>
          foldMod p q (x₁ + y) = foldMod p q (x₂ + y))).card =
        (Finset.univ.filter (fun s : ZMod p =>
          foldMod p q (s + (φ x₁ - φ x₂)) = foldMod p q s)).card := by
      refine Finset.card_bij (fun y _ => φ x₂ + φ y) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have ha : φ x₂ + φ y + (φ x₁ - φ x₂) = φ x₁ + φ y := by ring
        rw [ha, ← h x₁ y, ← h x₂ y, hy.2]
      · intro y₁ _ y₂ _ heq
        exact φ.injective (add_left_cancel heq)
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨φ.symm (s - φ x₂), ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply ψ.injective
        rw [h x₁ _, h x₂ _]
        simp only [Equiv.apply_symm_apply]
        have ha : φ x₁ + (s - φ x₂) = s + (φ x₁ - φ x₂) := by ring
        have hb : φ x₂ + (s - φ x₂) = s := by ring
        rw [ha, hb]
        exact hs.2
    rw [h1, h2]
  let δ : ZMod p → ZMod p := fun x => φ (x + (q : ZMod p)) - φ x
  have hδ_pm : ∀ x : ZMod p, δ x = (q : ZMod p) ∨ δ x = -(q : ZMod p) := by
    intro x
    have hcard := hagree (x + (q : ZMod p)) x
    have hsub : x + (q : ZMod p) - x = (q : ZMod p) := by ring
    rw [hsub] at hcard
    have hpeak : (Finset.univ.filter (fun s : ZMod p =>
        foldMod p q (s + (q : ZMod p)) = foldMod p q s)).card = p - q :=
      (card_foldMod_shift_agree_eq_sub_iff p q hp hq hqp (q : ZMod p)).mpr (Or.inl rfl)
    rw [hpeak] at hcard
    exact (card_foldMod_shift_agree_eq_sub_iff p q hp hq hqp (δ x)).mp hcard
  have hδ_step : ∀ x : ZMod p, δ (x + (q : ZMod p)) = δ x := by
    intro x
    by_contra hne
    have hneg : δ (x + (q : ZMod p)) = -δ x := by
      rcases hδ_pm x with hx | hx <;> rcases hδ_pm (x + (q : ZMod p)) with hxq | hxq
      · exact absurd (hxq.trans hx.symm) hne
      · rw [hx, hxq]
      · rw [hx, hxq, neg_neg]
      · exact absurd (hxq.trans hx.symm) hne
    have hφeq : φ (x + (q : ZMod p) + (q : ZMod p)) = φ x := by
      have hzero : φ (x + (q : ZMod p) + (q : ZMod p)) - φ x = 0 := by
        calc φ (x + (q : ZMod p) + (q : ZMod p)) - φ x
            = δ (x + (q : ZMod p)) + δ x := by dsimp only [δ]; ring
          _ = -δ x + δ x := by rw [hneg]
          _ = 0 := neg_add_cancel _
      exact sub_eq_zero.mp hzero
    have hxeq : x + (q : ZMod p) + (q : ZMod p) = x := φ.injective hφeq
    have h2q0 : (2 : ZMod p) * (q : ZMod p) = 0 := by
      calc (2 : ZMod p) * (q : ZMod p)
          = (x + (q : ZMod p) + (q : ZMod p)) - x := by ring
        _ = x - x := by rw [hxeq]
        _ = 0 := sub_self x
    exact mul_ne_zero h2ne0 hqne0 h2q0
  let ε : ZMod p := if δ 0 = (q : ZMod p) then 1 else -1
  have hδ0 : δ 0 = ε * (q : ZMod p) := by
    dsimp only [ε]
    split_ifs with hpos
    · rw [hpos, one_mul]
    · rcases hδ_pm 0 with hpos' | hneg
      · exact absurd hpos' hpos
      · rw [hneg, neg_one_mul]
  have hδ_mul : ∀ k : ℕ, δ ((k : ZMod p) * (q : ZMod p)) = δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ZMod p) * (q : ZMod p) = (k : ZMod p) * (q : ZMod p) + (q : ZMod p) := by
        push_cast; ring
      rw [hk, hδ_step, ih]
  have hφ_mul : ∀ k : ℕ,
      φ ((k : ZMod p) * (q : ZMod p)) = φ 0 + ε * ((k : ZMod p) * (q : ZMod p)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ZMod p) * (q : ZMod p) = (k : ZMod p) * (q : ZMod p) + (q : ZMod p) := by
        push_cast; ring
      have hstep : φ ((k : ZMod p) * (q : ZMod p) + (q : ZMod p)) =
          φ ((k : ZMod p) * (q : ZMod p)) + δ ((k : ZMod p) * (q : ZMod p)) := by
        dsimp only [δ]; ring
      rw [hk, hstep, ih, hδ_mul, hδ0]
      ring
  have hφ_aff : ∀ x : ZMod p, φ x = φ 0 + ε * x := by
    intro x
    let z : ZMod p := x * (q : ZMod p)⁻¹
    have hz : ((z.val : ℕ) : ZMod p) * (q : ZMod p) = x := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [z]
      rw [mul_assoc, inv_mul_cancel₀ hqne0, mul_one]
    have h1 := hφ_mul z.val
    rwa [hz] at h1
  by_cases hε : δ 0 = (q : ZMod p)
  · left
    have hε1 : ε = 1 := by simp [ε, hε]
    have htrans : ∀ s : ZMod p, ψ (foldMod p q s) = foldMod p q (s + (2 : ZMod p) * φ 0) := by
      intro s
      have hs := h s 0
      rw [add_zero] at hs
      rw [hs, hφ_aff s, hε1]
      congr 1
      ring
    obtain ⟨h2c0, hψ1⟩ :=
      foldMod_translate_rigidity p q hp hq hqp ψ ((2 : ZMod p) * φ 0) htrans
    have hc0 : φ 0 = 0 := by
      rcases mul_eq_zero.mp h2c0 with h2 | hc
      · exact absurd h2 h2ne0
      · exact hc
    refine ⟨Equiv.ext fun x => ?_, hψ1⟩
    rw [hφ_aff x, hc0, hε1]
    simp
  · right
    have hεn1 : ε = -1 := by simp [ε, hε]
    let ψ' : Equiv.Perm (ZMod q) := ψ * seamFlipOut p q
    have htrans : ∀ s : ZMod p,
        ψ' (foldMod p q s) = foldMod p q (s + ((2 : ZMod p) * φ 0 + 1)) := by
      intro s
      have h1 : ψ' (foldMod p q s) = ψ (foldMod p q (-1 - s)) := by
        simp only [ψ', Equiv.Perm.mul_apply, ← foldMod_neg_one_sub p q s]
      rw [h1]
      have hs := h (-1 - s) 0
      rw [add_zero] at hs
      rw [hs, hφ_aff (-1 - s), hεn1]
      congr 1
      ring
    obtain ⟨h2c1, hψ'1⟩ :=
      foldMod_translate_rigidity p q hp hq hqp ψ' ((2 : ZMod p) * φ 0 + 1) htrans
    have hc_flip : φ 0 = (((p - 1) / 2 : ℕ) : ZMod p) := by
      obtain ⟨m, hm⟩ := hodd
      have h2m1 : (2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) + 1 = 0 := by
        have hnat : 2 * ((p - 1) / 2) + 1 = p := by omega
        calc (2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) + 1
            = ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) := by push_cast; rfl
          _ = (p : ZMod p) := by rw [hnat]
          _ = 0 := ZMod.natCast_self p
      have hdiff : (2 : ZMod p) * (φ 0 - (((p - 1) / 2 : ℕ) : ZMod p)) = 0 := by
        calc (2 : ZMod p) * (φ 0 - (((p - 1) / 2 : ℕ) : ZMod p))
            = ((2 : ZMod p) * φ 0 + 1) - ((2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) + 1) := by
                ring
          _ = 0 - 0 := by rw [h2c1, h2m1]
          _ = 0 := sub_self 0
      rcases mul_eq_zero.mp hdiff with h2 | hsub
      · exact absurd h2 h2ne0
      · exact sub_eq_zero.mp hsub
    have hψ_flip : ψ = seamFlipOut p q := by
      calc ψ = ψ * 1 := (mul_one ψ).symm
        _ = ψ * (seamFlipOut p q * seamFlipOut p q) := by rw [seamFlipOut_mul_self]
        _ = ψ' * seamFlipOut p q := by dsimp only [ψ']; rw [mul_assoc]
        _ = 1 * seamFlipOut p q := by rw [hψ'1]
        _ = seamFlipOut p q := one_mul _
    refine ⟨Equiv.ext fun x => ?_, hψ_flip⟩
    rw [hφ_aff x, hc_flip, hεn1, seamFlipIn_apply]
    ring

/-- **Exact stabilizer theorem for Task 2:** for every pair of primes `q < p`,
`relabelFoldedTarget π_in π_out = foldedTarget p q` if and only if `(π_in, π_out)` is either
`(1, 1)` or the carry-seam reflection `(seamFlipIn p, seamFlipOut p q)`. -/
theorem relabelFoldedTarget_eq_self_iff
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    relabelFoldedTarget π_in π_out = foldedTarget p q ↔
      (π_in = 1 ∧ π_out = 1) ∨ (π_in = seamFlipIn p ∧ π_out = seamFlipOut p q) := by
  have hodd : Odd p := hp.odd_of_ne_two (by have := hq.two_le; omega)
  constructor
  · intro h
    have hint : ∀ x y : ZMod p,
        π_out.symm (foldMod p q (x + y)) = foldMod p q (π_in.symm x + π_in.symm y) := by
      intro x y
      have hxy := congrFun h (x, y)
      have hxy' := congrArg π_out.symm hxy
      simpa [relabelFoldedTarget, foldedTarget, addTarget] using hxy'.symm
    rcases foldMod_intertwine_eq_one_or_seamFlip p q hp hq hqp π_in.symm π_out.symm hint with
      ⟨hin, hout⟩ | ⟨hin, hout⟩
    · left
      exact ⟨inv_eq_one.mp hin, inv_eq_one.mp hout⟩
    · right
      exact ⟨by simpa [seamFlipIn_symm] using congrArg Equiv.symm hin,
        by simpa [seamFlipOut_symm] using congrArg Equiv.symm hout⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact relabelFoldedTarget_one p q
    · exact relabelFoldedTarget_seamFlip p q hodd

/-- **Exact Orbit–Stabilizer equivalence for Task 2:** for primes `q < p`, two relabellings induce
the same folded table iff they are equal or differ on the right by the order-2 carry-seam
reflection `(seamFlipIn p, seamFlipOut p q)`. -/
theorem relabelFoldedTarget_eq_iff
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in₁ π_in₂ : Equiv.Perm (ZMod p)) (π_out₁ π_out₂ : Equiv.Perm (ZMod q)) :
    relabelFoldedTarget π_in₁ π_out₁ = relabelFoldedTarget π_in₂ π_out₂ ↔
      (π_in₁ = π_in₂ ∧ π_out₁ = π_out₂) ∨
        (π_in₁ = π_in₂ * seamFlipIn p ∧ π_out₁ = π_out₂ * seamFlipOut p q) := by
  have hred :
      relabelFoldedTarget π_in₁ π_out₁ = relabelFoldedTarget π_in₂ π_out₂ ↔
        relabelFoldedTarget (π_in₂⁻¹ * π_in₁) (π_out₂⁻¹ * π_out₁) = foldedTarget p q := by
    constructor
    · intro h
      funext x
      rcases x with ⟨a, b⟩
      have h1 := congrFun h (π_in₂ a, π_in₂ b)
      have h2 := congrArg π_out₂.symm h1
      have hsymm : ∀ z : ZMod p, (π_in₂⁻¹ * π_in₁).symm z = π_in₁.symm (π_in₂ z) := by
        intro z
        change (π_in₂⁻¹ * π_in₁)⁻¹ z = π_in₁.symm (π_in₂ z)
        rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      simp only [relabelFoldedTarget, foldedTarget, addTarget, Equiv.Perm.mul_apply, hsymm]
      change π_out₂.symm (π_out₁ (foldMod p q (π_in₁.symm (π_in₂ a) + π_in₁.symm (π_in₂ b)))) =
        foldMod p q (a + b)
      simpa [relabelFoldedTarget, foldedTarget, addTarget] using h2
    · intro h
      funext x
      rcases x with ⟨a, b⟩
      have h1 := congrFun h (π_in₂.symm a, π_in₂.symm b)
      have h2 := congrArg π_out₂ h1
      have hsymm : ∀ z : ZMod p, (π_in₂⁻¹ * π_in₁).symm (π_in₂.symm z) = π_in₁.symm z := by
        intro z
        change (π_in₂⁻¹ * π_in₁)⁻¹ (π_in₂.symm z) = π_in₁.symm z
        rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      simp only [relabelFoldedTarget, foldedTarget, addTarget, Equiv.Perm.mul_apply, hsymm] at h2
      change π_out₂ (π_out₂.symm (π_out₁ (foldMod p q (π_in₁.symm a + π_in₁.symm b)))) =
        π_out₂ (foldMod p q (π_in₂.symm a + π_in₂.symm b)) at h2
      simpa [relabelFoldedTarget, foldedTarget, addTarget] using h2
  rw [hred, relabelFoldedTarget_eq_self_iff p q hp hq hqp]
  constructor
  · rintro (⟨hin, hout⟩ | ⟨hin, hout⟩)
    · left
      exact ⟨by simpa using congrArg (π_in₂ * ·) hin,
        by simpa using congrArg (π_out₂ * ·) hout⟩
    · right
      exact ⟨by simpa using congrArg (π_in₂ * ·) hin,
        by simpa using congrArg (π_out₂ * ·) hout⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; exact ⟨inv_mul_cancel _, inv_mul_cancel _⟩
    · right; exact ⟨inv_mul_cancel_left _ _, inv_mul_cancel_left _ _⟩

/-- General cardinality upper bound for `foldedHypothesisClass p q`: at most `p! * q!`. -/
theorem card_foldedHypothesisClass_le :
    Nat.card (foldedHypothesisClass p q) ≤ Nat.factorial p * Nat.factorial q := by
  have himg :
      (Finset.univ.image (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
        relabelFoldedTarget pair.1 pair.2)).card =
      Fintype.card {f // f ∈ foldedHypothesisClass p q} := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp [foldedHypothesisClass, Set.mem_range]
  rw [Nat.card_eq_fintype_card, ← himg]
  calc (Finset.univ.image (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
          relabelFoldedTarget pair.1 pair.2)).card
      ≤ (Finset.univ : Finset (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q))).card :=
        Finset.card_image_le
    _ = Nat.factorial p * Nat.factorial q := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
          ZMod.card, ZMod.card]

/-- Every fiber of `(π_in, π_out) ↦ relabelFoldedTarget π_in π_out` has exact cardinality `2`
for primes `q < p`. -/
theorem card_fiber_relabelFoldedTarget_prime
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    (Finset.univ.filter (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
      relabelFoldedTarget pair.1 pair.2 = relabelFoldedTarget π_in π_out)).card = 2 := by
  have h3p : 3 ≤ p := by have := hq.two_le; omega
  have hne : (π_in, π_out) ≠ (π_in * seamFlipIn p, π_out * seamFlipOut p q) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 : (1 : Equiv.Perm (ZMod p)) = seamFlipIn p := by
      have := congrArg (π_in⁻¹ * ·) h1
      simpa using this
    exact seamFlipIn_ne_one p h3p h2.symm
  have hset :
      Finset.univ.filter (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
        relabelFoldedTarget pair.1 pair.2 = relabelFoldedTarget π_in π_out) =
        {(π_in, π_out), (π_in * seamFlipIn p, π_out * seamFlipOut p q)} := by
    ext pair
    rcases pair with ⟨σ_in, σ_out⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    exact relabelFoldedTarget_eq_iff p q hp hq hqp σ_in π_in σ_out π_out
  rw [hset, Finset.card_pair hne]

/-- **Exact cardinality of `foldedHypothesisClass p q` for primes `q < p`:**
`Nat.card (foldedHypothesisClass p q) = (p.factorial * q.factorial) / 2`. -/
theorem card_foldedHypothesisClass_prime
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    Nat.card (foldedHypothesisClass p q) = (Nat.factorial p * Nat.factorial q) / 2 := by
  let F : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) → (ZMod p × ZMod p → ZMod q) :=
    fun pair => relabelFoldedTarget pair.1 pair.2
  have himg : (Finset.univ.image F).card = Fintype.card {f // f ∈ foldedHypothesisClass p q} := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp [F, foldedHypothesisClass, Set.mem_range]
  have hfib :
      (Finset.univ : Finset (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q))).card =
        ∑ f ∈ Finset.univ.image F,
          (Finset.univ.filter (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
            F pair = f)).card :=
    Finset.card_eq_sum_card_image F Finset.univ
  have hsum :
      ∑ f ∈ Finset.univ.image F,
          (Finset.univ.filter (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
            F pair = f)).card =
        (Finset.univ.image F).card * 2 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨⟨π_in, π_out⟩, -, rfl⟩ := Finset.mem_image.mp hf
    exact card_fiber_relabelFoldedTarget_prime p q hp hq hqp π_in π_out
  have hperm :
      (Finset.univ : Finset (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q))).card =
        Nat.factorial p * Nat.factorial q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      ZMod.card, ZMod.card]
  have hprod : Fintype.card {f // f ∈ foldedHypothesisClass p q} * 2 =
      Nat.factorial p * Nat.factorial q := by
    rw [← himg, ← hsum, ← hfib, hperm]
  rw [Nat.card_eq_fintype_card, ← hprod, Nat.mul_div_cancel _ (by omega)]

end AlgebraicFoundation

/-! ### Private Local Helpers (Collision-Free with `RelabelledModAddSampling`) -/

section PrivateHelpers

private theorem swap_mul_eq_mul_swap {p : ℕ} (π : Equiv.Perm (ZMod p)) (u v : ZMod p) :
    Equiv.swap u v * π = π * Equiv.swap (π.symm u) (π.symm v) := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = π.symm u
  · subst h1; simp
  by_cases h2 : x = π.symm v
  · subst h2; simp
  have hp1 : π x ≠ u := fun h => h1 (by simp [← h])
  have hp2 : π x ≠ v := fun h => h2 (by simp [← h])
  rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem pi_uniformOn_eq_uniformOn {p : ℕ} [NeZero p] (n : ℕ) :
    Measure.pi (fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p))) =
      uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p)) := by
  have hcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  have hcard_fun : Fintype.card (Fin n → ZMod p × ZMod p) = (p * p) ^ n := by
    rw [Fintype.card_fun, hcard, Fintype.card_fin]
  refine Measure.ext_of_singleton fun x => ?_
  have hsing : ({x} : Set (Fin n → ZMod p × ZMod p)) = Set.univ.pi (fun i => {x i}) := by
    ext y; simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  have hcoord : ∀ i : Fin n,
      uniformOn (Set.univ : Set (ZMod p × ZMod p)) {x i} = ((p * p : ℕ) : ℝ≥0∞)⁻¹ := by
    intro i
    rw [uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _), hcard, one_div]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hsing, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _), hcard_fun,
    one_div, Nat.cast_pow, ENNReal.inv_pow]

private theorem tvDist_deterministic_map_le {X Y : Type*} {n : ℕ}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P_X : Measure (Fin n → X)) [IsProbabilityMeasure P_X]
    {f₁ f₂ : X → Y}
    (hφ₁ : Measurable (fun (x : Fin n → X) (i : Fin n) => (x i, f₁ (x i))))
    (hφ₂ : Measurable (fun (x : Fin n → X) (i : Fin n) => (x i, f₂ (x i))))
    (hG : MeasurableSet {x : Fin n → X | ∀ i, f₁ (x i) = f₂ (x i)}) :
    Probability.tvDist (P_X.map (fun x i => (x i, f₁ (x i))))
        (P_X.map (fun x i => (x i, f₂ (x i)))) ≤
      1 - P_X {x : Fin n → X | ∀ i, f₁ (x i) = f₂ (x i)} := by
  let φ₁ : (Fin n → X) → (Fin n → X × Y) := fun x i => (x i, f₁ (x i))
  let φ₂ : (Fin n → X) → (Fin n → X × Y) := fun x i => (x i, f₂ (x i))
  let G : Set (Fin n → X) := {x | ∀ i, f₁ (x i) = f₂ (x i)}
  have h1G : (1 : ℝ≥0∞) - P_X G = P_X Gᶜ := by
    rw [measure_compl hG (measure_ne_top P_X G), measure_univ]
  rw [h1G]
  refine iSup₂_le fun E hE => ?_
  rw [Measure.map_apply hφ₁ hE, Measure.map_apply hφ₂ hE]
  have hEqG : φ₁ ⁻¹' E ∩ G = φ₂ ⁻¹' E ∩ G := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hagree⟩
      have hφ : φ₁ x = φ₂ x := funext fun i => by simp [φ₁, φ₂, hagree i]
      exact ⟨hφ ▸ hx, hagree⟩
    · rintro ⟨hx, hagree⟩
      have hφ : φ₁ x = φ₂ x := funext fun i => by simp [φ₁, φ₂, hagree i]
      exact ⟨hφ.symm ▸ hx, hagree⟩
  have hsplit₁ : (P_X (φ₁ ⁻¹' E)).toReal =
      (P_X (φ₁ ⁻¹' E ∩ G)).toReal + (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal := by
    have h := measure_inter_add_sdiff (φ₁ ⁻¹' E) hG (μ := P_X)
    rw [Set.sdiff_eq] at h
    rw [← h, ENNReal.toReal_add (measure_ne_top P_X _) (measure_ne_top P_X _)]
  have hsplit₂ : (P_X (φ₂ ⁻¹' E)).toReal =
      (P_X (φ₂ ⁻¹' E ∩ G)).toReal + (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal := by
    have h := measure_inter_add_sdiff (φ₂ ⁻¹' E) hG (μ := P_X)
    rw [Set.sdiff_eq] at h
    rw [← h, ENNReal.toReal_add (measure_ne_top P_X _) (measure_ne_top P_X _)]
  have hsub_eq : (P_X (φ₁ ⁻¹' E)).toReal - (P_X (φ₂ ⁻¹' E)).toReal =
      (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal - (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal := by
    rw [hsplit₁, hsplit₂, hEqG]; ring
  have h1_le : (P_X (φ₁ ⁻¹' E ∩ Gᶜ)).toReal ≤ (P_X Gᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top P_X _) (measure_mono Set.inter_subset_right)
  have h2_le : (P_X (φ₂ ⁻¹' E ∩ Gᶜ)).toReal ≤ (P_X Gᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top P_X _) (measure_mono Set.inter_subset_right)
  have habs : |(P_X (φ₁ ⁻¹' E)).toReal - (P_X (φ₂ ⁻¹' E)).toReal| ≤ (P_X Gᶜ).toReal := by
    rw [hsub_eq, abs_le]
    constructor
    · linarith [ENNReal.toReal_nonneg (a := P_X (φ₁ ⁻¹' E ∩ Gᶜ))]
    · linarith [ENNReal.toReal_nonneg (a := P_X (φ₂ ⁻¹' E ∩ Gᶜ))]
  calc ENNReal.ofReal |(P_X (φ₁ ⁻¹' E)).toReal - (P_X (φ₂ ⁻¹' E)).toReal|
      ≤ ENNReal.ofReal (P_X Gᶜ).toReal := ENNReal.ofReal_le_ofReal habs
    _ = P_X Gᶜ := ENNReal.ofReal_toReal (measure_ne_top P_X _)

end PrivateHelpers

/-! ## Section 1: Disagreement Geometry on `foldedHypothesisClass p q` -/

section DisagreementGeometry

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Number of input pairs `(a, b) ∈ ZMod p × ZMod p` where two folded predictors `f, g` disagree. -/
def foldedDisagreeCount (f g : ZMod p × ZMod p → ZMod q) : ℕ :=
  disagreeCount f g

/-- Population `0-1` disagreement fraction between two folded predictors under uniform inputs on
`ZMod p × ZMod p`. -/
def foldedDisagreeFrac (f g : ZMod p × ZMod p → ZMod q) : ℝ :=
  (foldedDisagreeCount f g : ℝ) / ((p : ℝ) * (p : ℝ))

omit [NeZero q] in
private theorem mem_disagreeSet_iff {f g : ZMod p × ZMod p → ZMod q} {x : ZMod p × ZMod p} :
    x ∈ disagreeSet f g ↔ f x ≠ g x := by
  simp [disagreeSet]

omit [NeZero q] in
/-- `foldedDisagreeFrac` coincides identically with `WithoutReplacement.disagreeFrac`. -/
theorem foldedDisagreeFrac_eq_disagreeFrac (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeFrac f g = disagreeFrac f g := by
  unfold foldedDisagreeFrac foldedDisagreeCount disagreeFrac
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]

/-- The finite hypothesis class `foldedHypothesisClass p q` as a `Finset`. -/
def foldedHypothesisFinset (p q : ℕ) [NeZero p] [NeZero q] :
    Finset (ZMod p × ZMod p → ZMod q) :=
  Finset.univ.image (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q) =>
    relabelFoldedTarget pair.1 pair.2)

theorem mem_foldedHypothesisFinset (f : ZMod p × ZMod p → ZMod q) :
    f ∈ foldedHypothesisFinset p q ↔ f ∈ foldedHypothesisClass p q := by
  simp [foldedHypothesisFinset, foldedHypothesisClass, Set.mem_range]

theorem card_foldedHypothesisFinset_prime
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    (foldedHypothesisFinset p q).card = (Nat.factorial p * Nat.factorial q) / 2 := by
  have himg : (foldedHypothesisFinset p q).card = Nat.card (foldedHypothesisClass p q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simpa using mem_foldedHypothesisFinset f
  rw [himg, card_foldedHypothesisClass_prime p q hp hq hqp]

private theorem factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  have haux : ∀ k : ℕ, k ≤ m → k.factorial ≤ m ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  exact haux m le_rfl

/-- Exact class size upper bound `Nat.card (foldedHypothesisClass p q) ≤ p ^ p * q ^ q`. -/
theorem card_foldedHypothesisClass_le_pow :
    Nat.card (foldedHypothesisClass p q) ≤ p ^ p * q ^ q := by
  calc Nat.card (foldedHypothesisClass p q)
      ≤ Nat.factorial p * Nat.factorial q := card_foldedHypothesisClass_le p q
    _ ≤ p ^ p * q ^ q := Nat.mul_le_mul (factorial_le_pow_self p) (factorial_le_pow_self q)

theorem card_foldedHypothesisFinset_le_pow :
    (foldedHypothesisFinset p q).card ≤ p ^ p * q ^ q := by
  have himg : (foldedHypothesisFinset p q).card = Nat.card (foldedHypothesisClass p q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simpa using mem_foldedHypothesisFinset f
  rw [himg]
  exact card_foldedHypothesisClass_le_pow

omit [NeZero q] in
theorem foldedDisagreeCount_self (f : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeCount f f = 0 := by
  simp [foldedDisagreeCount, disagreeCount, disagreeSet]

omit [NeZero q] in
theorem foldedDisagreeFrac_self (f : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeFrac f f = 0 := by
  simp [foldedDisagreeFrac, foldedDisagreeCount_self]

omit [NeZero q] in
theorem foldedDisagreeCount_symm (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeCount f g = foldedDisagreeCount g f := by
  unfold foldedDisagreeCount disagreeCount disagreeSet
  congr 1
  ext x
  simp [ne_comm]

omit [NeZero q] in
theorem foldedDisagreeFrac_symm (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeFrac f g = foldedDisagreeFrac g f := by
  unfold foldedDisagreeFrac
  rw [foldedDisagreeCount_symm]

omit [NeZero q] in
theorem foldedDisagreeCount_eq_zero_iff (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeCount f g = 0 ↔ f = g := by
  unfold foldedDisagreeCount disagreeCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    funext x
    by_contra hne
    exact h x (mem_disagreeSet_iff.mpr hne)
  · rintro rfl x hx
    exact mem_disagreeSet_iff.mp hx rfl

omit [NeZero q] in
theorem foldedDisagreeFrac_eq_zero_iff (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeFrac f g = 0 ↔ f = g := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  unfold foldedDisagreeFrac
  rw [div_eq_zero_iff, Nat.cast_eq_zero, foldedDisagreeCount_eq_zero_iff]
  constructor
  · rintro (h | h0)
    · exact h
    · exact absurd h0 (mul_pos hp_pos hp_pos).ne'
  · intro h
    exact Or.inl h

omit [NeZero q] in
theorem foldedDisagreeCount_le (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeCount f g ≤ p * p := by
  have h := disagreeCount_le_card f g
  rwa [Fintype.card_prod, ZMod.card] at h

omit [NeZero q] in
theorem foldedDisagreeFrac_nonneg (f g : ZMod p × ZMod p → ZMod q) :
    0 ≤ foldedDisagreeFrac f g := by
  rw [foldedDisagreeFrac_eq_disagreeFrac]
  exact disagreeFrac_nonneg f g

omit [NeZero q] in
theorem foldedDisagreeFrac_le_one (f g : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeFrac f g ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  unfold foldedDisagreeFrac
  rw [div_le_one (mul_pos hp_pos hp_pos)]
  exact_mod_cast foldedDisagreeCount_le f g

omit [NeZero q] in
theorem foldedDisagreeCount_triangle (f₁ f₂ h : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeCount f₁ f₂ ≤ foldedDisagreeCount h f₁ + foldedDisagreeCount h f₂ := by
  unfold foldedDisagreeCount disagreeCount
  have hsub : disagreeSet f₁ f₂ ⊆ disagreeSet h f₁ ∪ disagreeSet h f₂ := by
    intro x hx
    rw [mem_disagreeSet_iff] at hx
    rw [Finset.mem_union, mem_disagreeSet_iff, mem_disagreeSet_iff]
    by_cases h1 : h x = f₁ x
    · exact Or.inr (fun h2 => hx (h1.symm.trans h2))
    · exact Or.inl h1
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

omit [NeZero q] in
theorem foldedDisagreeFrac_triangle (f₁ f₂ h : ZMod p × ZMod p → ZMod q) :
    foldedDisagreeFrac f₁ f₂ ≤ foldedDisagreeFrac h f₁ + foldedDisagreeFrac h f₂ := by
  unfold foldedDisagreeFrac
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast foldedDisagreeCount_triangle f₁ f₂ h

/-- **`(π_in, π_out)`-conjugation invariance of `foldedDisagreeCount`:** left-multiplying both
input and output permutations preserves disagreement counts identically. -/
theorem foldedDisagreeCount_relabel_mul
    (π_in σ_in : Equiv.Perm (ZMod p)) (π_out σ_out : Equiv.Perm (ZMod q)) :
    foldedDisagreeCount (relabelFoldedTarget (π_in * σ_in) (π_out * σ_out))
        (relabelFoldedTarget π_in π_out) =
      foldedDisagreeCount (relabelFoldedTarget σ_in σ_out) (foldedTarget p q) := by
  unfold foldedDisagreeCount disagreeCount
  refine Finset.card_bij (fun x _ => (π_in.symm x.1, π_in.symm x.2)) ?_ ?_ ?_
  · intro x hx
    rw [mem_disagreeSet_iff] at hx ⊢
    intro heq
    apply hx
    have h1 : relabelFoldedTarget (π_in * σ_in) (π_out * σ_out) x =
        π_out (relabelFoldedTarget σ_in σ_out (π_in.symm x.1, π_in.symm x.2)) := rfl
    have h2 : relabelFoldedTarget π_in π_out x =
        π_out (foldedTarget p q (π_in.symm x.1, π_in.symm x.2)) := rfl
    rw [h1, h2, heq]
  · intro x₁ _ x₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (π_in.symm.injective h1) (π_in.symm.injective h2)
  · intro y hy
    rw [mem_disagreeSet_iff] at hy
    refine ⟨(π_in y.1, π_in y.2), ?_, by simp⟩
    rw [mem_disagreeSet_iff]
    intro heq
    apply hy
    have h1 : relabelFoldedTarget (π_in * σ_in) (π_out * σ_out) (π_in y.1, π_in y.2) =
        π_out (relabelFoldedTarget σ_in σ_out y) := by
      change (π_out * σ_out) (foldedTarget p q ((π_in * σ_in).symm (π_in y.1),
        (π_in * σ_in).symm (π_in y.2))) = _
      simp [relabelFoldedTarget, Equiv.Perm.mul_def]
    have h2 : relabelFoldedTarget π_in π_out (π_in y.1, π_in y.2) =
        π_out (foldedTarget p q y) := by
      simp [relabelFoldedTarget]
    rw [h1, h2] at heq
    exact π_out.injective heq

/-- **`(π_in, π_out)`-conjugation invariance of `foldedDisagreeFrac`.** -/
theorem foldedDisagreeFrac_relabel_mul
    (π_in σ_in : Equiv.Perm (ZMod p)) (π_out σ_out : Equiv.Perm (ZMod q)) :
    foldedDisagreeFrac (relabelFoldedTarget (π_in * σ_in) (π_out * σ_out))
        (relabelFoldedTarget π_in π_out) =
      foldedDisagreeFrac (relabelFoldedTarget σ_in σ_out) (foldedTarget p q) := by
  unfold foldedDisagreeFrac
  rw [foldedDisagreeCount_relabel_mul]

/-! ### Input touch sets and transposition-neighbor bounds -/

omit q [NeZero q] in
/-- The finite set of input pairs `(a, b) ∈ ZMod p × ZMod p` touching input token `u` in at least
one coordinate. Independent of `(π_in, π_out)` and of exact cardinality `2 * p - 1`. -/
def inputTouchSet (u : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun x : ZMod p × ZMod p => x.1 = u ∨ x.2 = u)

omit q [NeZero q] in
/-- Exact cardinality of `inputTouchSet u`: `2 * p - 1` for every `u : ZMod p`. -/
theorem card_inputTouchSet (u : ZMod p) : (inputTouchSet u).card = 2 * p - 1 := by
  let S1 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun b : ZMod p => (u, b))
  let S2 : Finset (ZMod p × ZMod p) := Finset.univ.image (fun a : ZMod p => (a, u))
  have hunion : inputTouchSet u = S1 ∪ S2 := by
    ext ⟨a, b⟩
    simp only [inputTouchSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, S1, S2, Prod.mk.injEq]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨b, rfl, rfl⟩
      · exact Or.inr ⟨a, rfl, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hS1 : S1.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card]
  have hS2 : S2.card = p := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, ZMod.card]
  have hinter : S1 ∩ S2 = {(u, u)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      S1, S2, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  have h := Finset.card_union_add_card_inter S1 S2
  rw [← hunion, hS1, hS2, hinter, Finset.card_singleton] at h
  have hp : 1 ≤ p := NeZero.pos p
  omega

omit q [NeZero q] in
/-- For distinct tokens `u ≠ v`, `inputTouchSet u ∩ inputTouchSet v = {(u, v), (v, u)}` has exact
cardinality `2`. -/
theorem card_inputTouchSet_inter {u v : ZMod p} (huv : u ≠ v) :
    (inputTouchSet u ∩ inputTouchSet v).card = 2 := by
  have hinter : inputTouchSet u ∩ inputTouchSet v = {(u, v), (v, u)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, inputTouchSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, h2⟩
      · rcases h2 with h2 | rfl
        · exact absurd h2 huv
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases h2 with rfl | h2
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd h2 huv
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hne : ((u, v) : ZMod p × ZMod p) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
  rw [hinter, Finset.card_pair hne]

omit q [NeZero q] in
/-- For distinct tokens `u ≠ v`, `inputTouchSet u ∪ inputTouchSet v` has exact cardinality `4 * p - 4`. -/
theorem card_inputTouchSet_union {u v : ZMod p} (huv : u ≠ v) :
    (inputTouchSet u ∪ inputTouchSet v).card = 4 * p - 4 := by
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by have := NeZero.ne p; omega
    subst hp1
    exact huv (Subsingleton.elim u v)
  have h := Finset.card_union_add_card_inter (inputTouchSet u) (inputTouchSet v)
  rw [card_inputTouchSet u, card_inputTouchSet v, card_inputTouchSet_inter huv] at h
  omega

/-- If an input pair `x` touches neither `u` nor `v`, then `relabelFoldedTarget (Equiv.swap u v * π_in) π_out`
agrees with `relabelFoldedTarget π_in π_out` at `x`. -/
theorem inputSwap_agrees_outside_touchSet
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} {x : ZMod p × ZMod p}
    (hu : x ∉ inputTouchSet u) (hv : x ∉ inputTouchSet v) :
    relabelFoldedTarget (Equiv.swap u v * π_in) π_out x =
      relabelFoldedTarget π_in π_out x := by
  simp only [inputTouchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu hv
  unfold relabelFoldedTarget
  have h1 : (Equiv.swap u v * π_in).symm x.1 = π_in.symm x.1 := by
    simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hu.1 hv.1]
  have h2 : (Equiv.swap u v * π_in).symm x.2 = π_in.symm x.2 := by
    simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hu.2 hv.2]
  rw [h1, h2]

/-- **Transposition-neighbor disagreement upper bound (`≤ 4 * p`):** swapping two input tokens
`u, v` changes at most `4 * p` entries of `relabelFoldedTarget π_in π_out`. -/
theorem foldedDisagreeCount_inputSwap_le
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (u v : ZMod p) :
    foldedDisagreeCount (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
        (relabelFoldedTarget π_in π_out) ≤ 4 * p := by
  have hsub : disagreeSet (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
        (relabelFoldedTarget π_in π_out) ⊆ inputTouchSet u ∪ inputTouchSet v := by
    intro x hx
    rw [mem_disagreeSet_iff] at hx
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    exact hx (inputSwap_agrees_outside_touchSet π_in π_out hnot.1 hnot.2)
  calc foldedDisagreeCount (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
          (relabelFoldedTarget π_in π_out)
      ≤ (inputTouchSet u ∪ inputTouchSet v).card := Finset.card_le_card hsub
    _ ≤ (inputTouchSet u).card + (inputTouchSet v).card := Finset.card_union_le _ _
    _ = (2 * p - 1) + (2 * p - 1) := by rw [card_inputTouchSet, card_inputTouchSet]
    _ ≤ 4 * p := by omega

/-- **Transposition-neighbor disagreement fraction upper bound (`≤ 4 / p`).** -/
theorem foldedDisagreeFrac_inputSwap_le
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (u v : ZMod p) :
    foldedDisagreeFrac (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
        (relabelFoldedTarget π_in π_out) ≤ 4 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  unfold foldedDisagreeFrac
  rw [div_le_div_iff₀ (mul_pos hp_pos hp_pos) hp_pos]
  have hle : (foldedDisagreeCount (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
      (relabelFoldedTarget π_in π_out) : ℝ) ≤ 4 * (p : ℝ) := by
    exact_mod_cast foldedDisagreeCount_inputSwap_le π_in π_out u v
  nlinarith

/-- **Strict distinctness of input transposition neighbors (`p ≥ 5`):** for primes `q < p` with
`5 ≤ p` and distinct `u ≠ v`, `Equiv.swap u v * π_in` produces a strictly different folded target
(since `seamFlipIn p` fixes at most `1` point while a transposition fixes `p - 2 ≥ 3` points). -/
theorem inputSwap_relabelFoldedTarget_ne
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} (huv : u ≠ v) :
    relabelFoldedTarget (Equiv.swap u v * π_in) π_out ≠ relabelFoldedTarget π_in π_out := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro heq
  rw [relabelFoldedTarget_eq_iff p q hp hq hqp] at heq
  rcases heq with ⟨hin, _⟩ | ⟨hin, _⟩
  · have h1 : Equiv.swap u v = 1 := mul_right_cancel (hin.trans (one_mul π_in).symm)
    have hu := congrArg (fun σ : Equiv.Perm (ZMod p) => σ u) h1
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hu
    exact huv hu.symm
  · have hswap_eq : Equiv.swap (π_in.symm u) (π_in.symm v) = seamFlipIn p := by
      have hconj := swap_mul_eq_mul_swap π_in u v
      exact mul_left_cancel (hconj.symm.trans hin)
    let a : ZMod p := π_in.symm u
    let b : ZMod p := π_in.symm v
    have hab : a ≠ b := fun h => huv (π_in.symm.injective h)
    let F : Finset (ZMod p) := Finset.univ \ {a, b}
    have hF_card : 2 ≤ F.card := by
      have h1 : p - 2 ≤ F.card := by
        calc p - 2 = (Finset.univ : Finset (ZMod p)).card - ({a, b} : Finset (ZMod p)).card := by
              rw [Finset.card_univ, ZMod.card, Finset.card_pair hab]
          _ ≤ (Finset.univ \ ({a, b} : Finset (ZMod p))).card := Finset.le_card_sdiff _ _
      omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    have hfix : ∀ x ∈ F, seamFlipIn p x = x := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [← hswap_eq]
      exact Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2
    have h1 := hfix x₁ hx₁
    have h2 := hfix x₂ hx₂
    simp only [seamFlipIn_apply] at h1 h2
    have h2diff : (2 : ZMod p) * (x₁ - x₂) = 0 := by
      calc (2 : ZMod p) * (x₁ - x₂)
          = ((((p - 1) / 2 : ℕ) : ZMod p) - x₂ - x₂) -
              ((((p - 1) / 2 : ℕ) : ZMod p) - x₁ - x₁) := by ring
        _ = (x₂ - x₂) - (x₁ - x₁) := by rw [h2, h1]
        _ = 0 := by ring
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases mul_eq_zero.mp h2diff with h20 | hsub0
    · exact h2ne0 h20
    · exact hxne (sub_eq_zero.mp hsub0)

/-- Helper: if `b₀ = a₀ + (q : ZMod p)` and both `a₀, b₀` lie in the shift-disagreement set
`{x | foldMod p q (b₀ + x) ≠ foldMod p q (a₀ + x)}`, then `3 ≤ q` and `foldMod p q (2a₀) ≠ foldMod p q (2b₀)`. -/
private theorem foldMod_double_ne_of_shift_q
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    {a₀ b₀ : ZMod p} (hb : b₀ = a₀ + (q : ZMod p))
    (ha : foldMod p q (b₀ + a₀) ≠ foldMod p q (a₀ + a₀))
    (hb' : foldMod p q (b₀ + b₀) ≠ foldMod p q (a₀ + b₀)) :
    3 ≤ q ∧ foldMod p q (a₀ + a₀) ≠ foldMod p q (b₀ + b₀) := by
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have hqval : ((q : ZMod p)).val = q := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  have hwrap : ∀ s : ZMod p, foldMod p q (s + (q : ZMod p)) ≠ foldMod p q s →
      p ≤ s.val + q ∧ (s + (q : ZMod p)).val = s.val + q - p := by
    intro s hne
    have hs_lt : s.val < p := ZMod.val_lt s
    have hge : p ≤ s.val + q := by
      by_contra hlt
      push Not at hlt
      apply hne
      unfold foldMod
      rw [ZMod.val_add, hqval, Nat.mod_eq_of_lt hlt, Nat.cast_add, ZMod.natCast_self, add_zero]
    refine ⟨hge, ?_⟩
    rw [ZMod.val_add, hqval]
    have h1 : s.val + q = (s.val + q - p) + p := by omega
    conv_lhs => rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  let s : ZMod p := a₀ + a₀
  have hs1 : b₀ + a₀ = s + (q : ZMod p) := by subst hb; dsimp only [s]; ring
  have hs2 : a₀ + b₀ = s + (q : ZMod p) := by subst hb; dsimp only [s]; ring
  have hs3 : b₀ + b₀ = (s + (q : ZMod p)) + (q : ZMod p) := by subst hb; dsimp only [s]; ring
  have hw1 := hwrap s (hs1 ▸ ha)
  have hw2 := hwrap (s + (q : ZMod p)) (by rw [← hs3, ← hs2]; exact hb')
  have hs_lt : s.val < p := ZMod.val_lt s
  have hlt2q : p < 2 * q := by omega
  have hq3 : 3 ≤ q := by omega
  refine ⟨hq3, ?_⟩
  intro heq
  have hnat : (b₀ + b₀).val + 2 * p = s.val + 2 * q := by
    rw [hs3, hw2.2, hw1.2]
    omega
  have hcast : (((b₀ + b₀).val : ℕ) : ZMod q) + ((2 * p : ℕ) : ZMod q) =
      ((s.val : ℕ) : ZMod q) + ((2 * q : ℕ) : ZMod q) := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) hnat
    simpa [Nat.cast_add] using h
  have h2q0 : ((2 * q : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hf_eq : ((s.val : ℕ) : ZMod q) = (((b₀ + b₀).val : ℕ) : ZMod q) := heq
  rw [h2q0, add_zero, hf_eq] at hcast
  have h2p0 : ((2 * p : ℕ) : ZMod q) = 0 := add_left_cancel (hcast.trans (add_zero _).symm)
  have hdvd : q ∣ 2 * p := (ZMod.natCast_eq_zero_iff (2 * p) q).mp h2p0
  rcases hq.dvd_mul.mp hdvd with hd2 | hdp
  · have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hd2
    omega
  · exact hndvd hdp

/-- **Sharp transposition-neighbor disagreement lower bound (`≥ 2 * q`):** for EVERY pair of primes
`q < p` with `5 ≤ p` and ANY distinct `u ≠ v`, swapping `u` and `v` changes at least `2 * q`
entries of `relabelFoldedTarget π_in π_out` (attained sharply at `p = 5, q = 3`, `swap 0 2`). -/
theorem foldedDisagreeCount_inputSwap_ge
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} (huv : u ≠ v) :
    2 * q ≤ foldedDisagreeCount (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
        (relabelFoldedTarget π_in π_out) := by
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have hq2 : 2 ≤ q := hq.two_le
  have hconj : Equiv.swap u v * π_in = π_in * Equiv.swap (π_in.symm u) (π_in.symm v) :=
    swap_mul_eq_mul_swap π_in u v
  have hred : foldedDisagreeCount (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
        (relabelFoldedTarget π_in π_out) =
      foldedDisagreeCount (relabelFoldedTarget (Equiv.swap (π_in.symm u) (π_in.symm v)) 1)
        (foldedTarget p q) := by
    rw [hconj]
    have hout : π_out = π_out * (1 : Equiv.Perm (ZMod q)) := (mul_one π_out).symm
    conv_lhs => arg 1; rw [hout]
    exact foldedDisagreeCount_relabel_mul π_in (Equiv.swap (π_in.symm u) (π_in.symm v)) π_out 1
  rw [hred]
  set a : ZMod p := π_in.symm u
  set b : ZMod p := π_in.symm v
  have hab : a ≠ b := fun h => huv (π_in.symm.injective h)
  let D : Finset (ZMod p) :=
    Finset.univ.filter (fun x : ZMod p => foldMod p q (b + x) ≠ foldMod p q (a + x))
  let A : Finset (ZMod p) :=
    Finset.univ.filter (fun x : ZMod p => foldMod p q (b + x) = foldMod p q (a + x))
  have hA_eq : A.card =
      (Finset.univ.filter (fun s : ZMod p => foldMod p q (s + (b - a)) = foldMod p q s)).card := by
    refine Finset.card_bij (fun x _ => a + x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum : a + x + (b - a) = b + x := by ring
      rw [hsum]
      exact hx.2
    · intro x₁ _ x₂ _ h; exact add_left_cancel h
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨s - a, ?_, add_sub_cancel a s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum : b + (s - a) = s + (b - a) := by ring
      have hsum2 : a + (s - a) = s := by ring
      rw [hsum, hsum2]
      exact hs.2
  have hd_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hA_le : A.card ≤ p - q := by
    rw [hA_eq, card_foldMod_shift_agree p q hndvd (b - a)]
    simp only [hd_ne, ↓reduceIte]
    have hd_pos : 0 < (b - a).val :=
      Nat.pos_of_ne_zero (fun h0 => hd_ne ((ZMod.val_eq_zero _).mp h0))
    have hd_lt : (b - a).val < p := ZMod.val_lt _
    split_ifs with h1 h2
    · have hqle : q ≤ (b - a).val := Nat.le_of_dvd hd_pos h1
      omega
    · have hqle : q ≤ p - (b - a).val := Nat.le_of_dvd (by omega) h2
      omega
    · omega
  have hAD : A.card + D.card = p := by
    have hD : D = Finset.univ.filter (fun x : ZMod p => ¬ foldMod p q (b + x) = foldMod p q (a + x)) := rfl
    rw [hD, Finset.card_filter_add_card_filter_not]
    simp [ZMod.card]
  have hD_ge : q ≤ D.card := by omega
  let D' : Finset (ZMod p) := D \ {a, b}
  set f2 := relabelFoldedTarget (Equiv.swap a b) (1 : Equiv.Perm (ZMod q))
  set f1 := foldedTarget p q
  let S1 : Finset (ZMod p × ZMod p) := D'.image (fun x => (a, x))
  let S2 : Finset (ZMod p × ZMod p) := D'.image (fun x => (b, x))
  let S3 : Finset (ZMod p × ZMod p) := D'.image (fun x => (x, a))
  let S4 : Finset (ZMod p × ZMod p) := D'.image (fun x => (x, b))
  have hS1_card : S1.card = D'.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have hS2_card : S2.card = D'.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have hS3_card : S3.card = D'.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have hS4_card : S4.card = D'.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have hnot_ab : ∀ x ∈ D', x ≠ a ∧ x ≠ b := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hx.2
  have hS12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p1 hp1 hp2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hp2
    exact hab (Prod.mk.inj heq).1.symm
  have hS13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro p1 hp1 hp3
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hp3
    exact (hnot_ab y hy).1 (Prod.mk.inj heq).1
  have hS14 : Disjoint S1 S4 := by
    rw [Finset.disjoint_left]
    intro p1 hp1 hp4
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hp4
    exact (hnot_ab x hx).2 (Prod.mk.inj heq).2.symm
  have hS23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro p1 hp2 hp3
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp2
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hp3
    exact (hnot_ab x hx).1 (Prod.mk.inj heq).2.symm
  have hS24 : Disjoint S2 S4 := by
    rw [Finset.disjoint_left]
    intro p1 hp2 hp4
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp2
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hp4
    exact (hnot_ab y hy).2 (Prod.mk.inj heq).1
  have hS34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]
    intro p1 hp3 hp4
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp3
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hp4
    exact hab (Prod.mk.inj heq).2.symm
  let U : Finset (ZMod p × ZMod p) := S1 ∪ S2 ∪ S3 ∪ S4
  have hU_card : U.card = 4 * D'.card := by
    have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hS13, hS23⟩
    have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hS14, hS24⟩, hS34⟩
    rw [show U = (S1 ∪ S2 ∪ S3) ∪ S4 from rfl,
      Finset.card_union_of_disjoint hd123_4,
      Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hS12,
      hS1_card, hS2_card, hS3_card, hS4_card]
    omega
  have hU_sub : U ⊆ disagreeSet f2 f1 := by
    intro p1 hp1
    rw [mem_disagreeSet_iff]
    simp only [U, S1, S2, S3, S4, Finset.mem_union, Finset.mem_image] at hp1
    rcases hp1 with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · have hne_ab := hnot_ab x hx
      have hxD : foldMod p q (b + x) ≠ foldMod p q (a + x) :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      simpa [f2, f1, relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2] using hxD
    · have hne_ab := hnot_ab x hx
      have hxD : foldMod p q (a + x) ≠ foldMod p q (b + x) :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.symm
      simpa [f2, f1, relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2] using hxD
    · have hne_ab := hnot_ab x hx
      have hxD : foldMod p q (b + x) ≠ foldMod p q (a + x) :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      simpa [f2, f1, relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2, add_comm] using hxD
    · have hne_ab := hnot_ab x hx
      have hxD : foldMod p q (a + x) ≠ foldMod p q (b + x) :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.symm
      simpa [f2, f1, relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2, add_comm] using hxD
  by_cases hD'_big : q - 1 ≤ D'.card
  · have hle : U.card ≤ foldedDisagreeCount f2 f1 := Finset.card_le_card hU_sub
    rw [hU_card] at hle
    omega
  · have hD'_ge : D.card - 2 ≤ D'.card := by
      have hcard2 : ({a, b} : Finset (ZMod p)).card = 2 := Finset.card_pair hab
      simpa [D', hcard2] using Finset.le_card_sdiff ({a, b} : Finset (ZMod p)) D
    have hD_eq : D.card = q := by omega
    have hD'_eq : D'.card = q - 2 := by omega
    have haD : a ∈ D := by
      by_contra hna
      have hsub : D \ {a, b} = D \ {b} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hx, _, hxb⟩; exact ⟨hx, hxb⟩
        · rintro ⟨hx, hxb⟩; exact ⟨hx, fun hxa => hna (hxa ▸ hx), hxb⟩
      have hge1 : D.card - 1 ≤ D'.card := by
        have := Finset.le_card_sdiff ({b} : Finset (ZMod p)) D
        simpa [D', hsub] using this
      omega
    have hbD : b ∈ D := by
      by_contra hnb
      have hsub : D \ {a, b} = D \ {a} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hx, hxa, _⟩; exact ⟨hx, hxa⟩
        · rintro ⟨hx, hxa⟩; exact ⟨hx, hxa, fun hxb => hnb (hxb ▸ hx)⟩
      have hge1 : D.card - 1 ≤ D'.card := by
        have := Finset.le_card_sdiff ({a} : Finset (ZMod p)) D
        simpa [D', hsub] using this
      omega
    have hA_eq_sub : (Finset.univ.filter (fun s : ZMod p =>
        foldMod p q (s + (b - a)) = foldMod p q s)).card = p - q := by
      rw [← hA_eq]
      omega
    have hshift := (card_foldMod_shift_agree_eq_sub_iff p q hp hq hqp (b - a)).mp hA_eq_sub
    have ha_ne : foldMod p q (b + a) ≠ foldMod p q (a + a) := (Finset.mem_filter.mp haD).2
    have hb_ne : foldMod p q (b + b) ≠ foldMod p q (a + b) := (Finset.mem_filter.mp hbD).2
    have hdiag : 3 ≤ q ∧ foldMod p q (a + a) ≠ foldMod p q (b + b) := by
      rcases hshift with hpos | hneg
      · exact foldMod_double_ne_of_shift_q hp hq hqp hp5
          (by linear_combination hpos) ha_ne hb_ne
      · have hres := foldMod_double_ne_of_shift_q hp hq hqp hp5
          (a₀ := b) (b₀ := a) (by linear_combination -hneg) hb_ne.symm ha_ne.symm
        exact ⟨hres.1, hres.2.symm⟩
    let V : Finset (ZMod p × ZMod p) := {(a, a), (b, b)}
    have hV_card : V.card = 2 := Finset.card_pair (fun h => hab (Prod.mk.inj h).1)
    have hUV_disj : Disjoint U V := by
      rw [Finset.disjoint_right]
      intro p1 hp1 hpU
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hp1
      simp only [U, S1, S2, S3, S4, Finset.mem_union, Finset.mem_image] at hpU
      rcases hp1 with rfl | rfl <;>
        rcases hpU with ((⟨x, hx, heq⟩ | ⟨x, hx, heq⟩) | ⟨x, hx, heq⟩) | ⟨x, hx, heq⟩
      · exact (hnot_ab x hx).1 (Prod.mk.inj heq).2
      · exact hab (Prod.mk.inj heq).1.symm
      · exact (hnot_ab x hx).1 (Prod.mk.inj heq).1
      · exact hab (Prod.mk.inj heq).2.symm
      · exact hab (Prod.mk.inj heq).1
      · exact (hnot_ab x hx).2 (Prod.mk.inj heq).2
      · exact hab (Prod.mk.inj heq).2
      · exact (hnot_ab x hx).2 (Prod.mk.inj heq).1
    have hV_sub : V ⊆ disagreeSet f2 f1 := by
      intro p1 hp1
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hp1
      rw [mem_disagreeSet_iff]
      rcases hp1 with rfl | rfl
      · simpa [f2, f1, relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
          Equiv.swap_apply_left] using hdiag.2.symm
      · simpa [f2, f1, relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
          Equiv.swap_apply_right] using hdiag.2
    have htot : (U ∪ V).card ≤ foldedDisagreeCount f2 f1 :=
      Finset.card_le_card (Finset.union_subset hU_sub hV_sub)
    rw [Finset.card_union_of_disjoint hUV_disj, hU_card, hV_card, hD'_eq] at htot
    have hq3 := hdiag.1
    omega

/-- **Sharp transposition-neighbor disagreement fraction lower bound (`≥ 2 * q / p²`).** -/
theorem foldedDisagreeFrac_inputSwap_ge
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} (huv : u ≠ v) :
    2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      foldedDisagreeFrac (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
        (relabelFoldedTarget π_in π_out) := by
  unfold foldedDisagreeFrac
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast foldedDisagreeCount_inputSwap_ge hp hq hqp hp5 π_in π_out huv

/-- Positive disagreement count for any input transposition neighbor (`p ≥ 5`). -/
theorem foldedDisagreeCount_inputSwap_pos
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} (huv : u ≠ v) :
    0 < foldedDisagreeCount (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)
      (relabelFoldedTarget π_in π_out) := by
  have hge := foldedDisagreeCount_inputSwap_ge hp hq hqp hp5 π_in π_out huv
  have hqpos : 0 < q := hq.pos
  omega

/-- **Universal positive separation on `foldedHypothesisClass p q`:** any two distinct hypotheses
`f ≠ g` in `foldedHypothesisClass p q` (for `2 ≤ p`) disagree on at least `2` input pairs
(a single disagreement is forbidden because every row has identical output-fiber histogram). -/
theorem two_le_foldedDisagreeCount_of_ne (hp2 : 2 ≤ p)
    {f g : ZMod p × ZMod p → ZMod q}
    (hf : f ∈ foldedHypothesisClass p q) (hg : g ∈ foldedHypothesisClass p q)
    (hne : f ≠ g) :
    2 ≤ foldedDisagreeCount f g := by
  obtain ⟨⟨π_in₁, π_out₁⟩, rfl⟩ := hf
  obtain ⟨⟨π_in₂, π_out₂⟩, rfl⟩ := hg
  dsimp only at *
  have hpos : 1 ≤ foldedDisagreeCount (relabelFoldedTarget π_in₁ π_out₁)
      (relabelFoldedTarget π_in₂ π_out₂) := by
    by_contra h0
    have hzero : foldedDisagreeCount (relabelFoldedTarget π_in₁ π_out₁)
        (relabelFoldedTarget π_in₂ π_out₂) = 0 := by omega
    exact hne ((foldedDisagreeCount_eq_zero_iff _ _).mp hzero)
  by_contra hlt
  have hcard1 : (disagreeSet (relabelFoldedTarget π_in₁ π_out₁)
      (relabelFoldedTarget π_in₂ π_out₂)).card = 1 := by
    unfold foldedDisagreeCount disagreeCount at hpos hlt
    omega
  obtain ⟨⟨a, b⟩, hsing⟩ := Finset.card_eq_one.mp hcard1
  have hab_ne : relabelFoldedTarget π_in₁ π_out₁ (a, b) ≠
      relabelFoldedTarget π_in₂ π_out₂ (a, b) := by
    have hmem : (a, b) ∈ disagreeSet (relabelFoldedTarget π_in₁ π_out₁)
        (relabelFoldedTarget π_in₂ π_out₂) := by rw [hsing]; simp
    exact mem_disagreeSet_iff.mp hmem
  have hother : ∀ x : ZMod p × ZMod p, x ≠ (a, b) →
      relabelFoldedTarget π_in₁ π_out₁ x = relabelFoldedTarget π_in₂ π_out₂ x := by
    intro x hx
    by_contra hne_x
    have hmem : x ∈ disagreeSet (relabelFoldedTarget π_in₁ π_out₁)
        (relabelFoldedTarget π_in₂ π_out₂) := mem_disagreeSet_iff.mpr hne_x
    rw [hsing, Finset.mem_singleton] at hmem
    exact hx hmem
  have ha'_ex : ∃ a' : ZMod p, a' ≠ a := by
    refine ⟨a + 1, ?_⟩
    intro h
    have h10 : (1 : ZMod p) = 0 := by
      have := congrArg (fun z : ZMod p => z - a) h
      simpa using this
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_zero, show (1 : ZMod p).val = 1 by
      simpa using (ZMod.val_natCast 1 (n := p)).trans (Nat.mod_eq_of_lt (by omega))] at hv
    omega
  obtain ⟨a', ha'⟩ := ha'_ex
  let y : ZMod q := relabelFoldedTarget π_in₁ π_out₁ (a, b)
  have hrow_a' :
      (Finset.univ.filter (fun x : ZMod p => relabelFoldedTarget π_in₁ π_out₁ (a', x) = y)).card =
      (Finset.univ.filter (fun x : ZMod p => relabelFoldedTarget π_in₂ π_out₂ (a', x) = y)).card := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hother (a', x) (fun h => ha' (Prod.mk.inj h).1)]
  have hrow_a_eq :
      (Finset.univ.filter (fun x : ZMod p => relabelFoldedTarget π_in₁ π_out₁ (a, x) = y)).card =
      (Finset.univ.filter (fun x : ZMod p => relabelFoldedTarget π_in₂ π_out₂ (a, x) = y)).card := by
    rw [card_relabelFoldedTarget_row_fiber p q π_in₁ π_out₁ a y,
      card_relabelFoldedTarget_row_fiber p q π_in₂ π_out₂ a y,
      ← card_relabelFoldedTarget_row_fiber p q π_in₁ π_out₁ a' y,
      ← card_relabelFoldedTarget_row_fiber p q π_in₂ π_out₂ a' y]
    exact hrow_a'
  have hssub :
      Finset.univ.filter (fun x : ZMod p => relabelFoldedTarget π_in₂ π_out₂ (a, x) = y) ⊂
      Finset.univ.filter (fun x : ZMod p => relabelFoldedTarget π_in₁ π_out₁ (a, x) = y) := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ x, ?_⟩
      by_cases hxb : x = b
      · subst hxb
        exact absurd hx.2 hab_ne.symm
      · rw [hother (a, x) (fun h => hxb (Prod.mk.inj h).2)]
        exact hx.2
    · intro heq
      have hb1 : b ∈ Finset.univ.filter (fun x : ZMod p =>
          relabelFoldedTarget π_in₁ π_out₁ (a, x) = y) := Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩
      rw [← heq, Finset.mem_filter] at hb1
      exact hab_ne hb1.2.symm
  have hlt_card := Finset.card_lt_card hssub
  omega

/-- Universal positive disagreement-fraction separation `2 / p²` on `foldedHypothesisClass p q`. -/
theorem two_div_sq_le_foldedDisagreeFrac_of_ne (hp2 : 2 ≤ p)
    {f g : ZMod p × ZMod p → ZMod q}
    (hf : f ∈ foldedHypothesisClass p q) (hg : g ∈ foldedHypothesisClass p q)
    (hne : f ≠ g) :
    (2 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ foldedDisagreeFrac f g := by
  unfold foldedDisagreeFrac
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast two_le_foldedDisagreeCount_of_ne hp2 hf hg hne

end DisagreementGeometry

/-! ## Section 2: Regime 1 — `Sampling.WithoutReplacement` (`Sampling.GuardedWithoutReplacement`) -/

section Regime1WithoutReplacement

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Canonical without-replacement dataset law of size `n` for relabelled folded modular addition. -/
def foldedWithoutReplacementLaw (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    Measure (Fin n → (ZMod p × ZMod p) × ZMod q) :=
  (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}).bind
    (Sampling.labelled (relabelFoldedTask π_in π_out))

theorem foldedWithoutReplacementLaw_withoutReplacement
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    Sampling.WithoutReplacement (relabelFoldedTask π_in π_out)
      (foldedWithoutReplacementLaw p q π_in π_out n) :=
  rfl

theorem foldedWithoutReplacementLaw_guarded
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out)
      (foldedWithoutReplacementLaw p q π_in π_out n) where
  withoutReplacement := rfl
  pos_n := hn1
  le_card := by rw [Fintype.card_prod, ZMod.card]; exact hn2

theorem isProbabilityMeasure_foldedWithoutReplacementLaw
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    IsProbabilityMeasure (foldedWithoutReplacementLaw p q π_in π_out n) :=
  (foldedWithoutReplacementLaw_guarded π_in π_out hn1 hn2).isProbabilityMeasure

/-- **Sharp hypergeometric finite-class without-replacement uniform generalization bound for Task 2:**
for primes `q < p`, `1 ≤ n ≤ p²`, and any `ε : ℝ`,
`Pr_WoR[∃ h ∈ foldedHypothesisClass p q, empErr = 0 ∧ foldedDisagreeFrac h f* > ε]`
`≤ ((p! * q!) / 2) * ((p² - ⌈ε p²⌉₊).descFactorial n / (p²).descFactorial n)`. -/
theorem folded_withoutReplacement_hypergeom_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S)
    (ε : ℝ) :
    S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
        ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) *
          (((p * p - Nat.ceil (ε * ((p * p : ℕ) : ℝ))).descFactorial n : ℝ) /
            ((p * p).descFactorial n : ℝ))) := by
  have hevent :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
            ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} =
        {d | ∃ h ∈ foldedHypothesisFinset p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < disagreeFrac h (relabelFoldedTarget π_in π_out)} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_foldedHypothesisFinset, foldedDisagreeFrac_eq_disagreeFrac]
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by
    rw [Fintype.card_prod, ZMod.card]
  rw [hevent, ← card_foldedHypothesisFinset_prime hp hq hqp]
  simpa only [hXcard] using
    withoutReplacement_finite_class_hypergeom_bound hG.pos_n hG.le_card
      (relabelFoldedTask_deterministic π_in π_out) hG.withoutReplacement
      (foldedHypothesisFinset p q) ε

/-- **Finite-class without-replacement uniform generalization bound for Task 2:**
for primes `q < p`, `1 ≤ n ≤ p²`, and any `ε : ℝ`,
`Pr_WoR[∃ h ∈ foldedHypothesisClass p q, empErr = 0 ∧ foldedDisagreeFrac h f* > ε]`
`≤ ((p! * q!) / 2) * exp (-n * ε)`. -/
theorem folded_withoutReplacement_uniform_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S)
    (ε : ℝ) :
    S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
        ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
  have hevent :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
            ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} =
        {d | ∃ h ∈ foldedHypothesisFinset p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < disagreeFrac h (relabelFoldedTarget π_in π_out)} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_foldedHypothesisFinset, foldedDisagreeFrac_eq_disagreeFrac]
  rw [hevent, ← card_foldedHypothesisFinset_prime hp hq hqp]
  exact withoutReplacement_finite_class_zero_empRisk_bound hG.pos_n hG.le_card
    (relabelFoldedTask_deterministic π_in π_out) hG.withoutReplacement
    (foldedHypothesisFinset p q) ε

/-- **Without-replacement PAC sample complexity corollary:** whenever
`n ≥ (1 / ε) * log (((p! * q!) / 2) / δ)`, any zero-empirical-error hypothesis in
`foldedHypothesisClass p q` has population 0-1 risk at most `ε` with probability `≥ 1 - δ`. -/
theorem folded_withoutReplacement_pac_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : (1 / ε) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
      (n : ℝ)) :
    S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
        ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal δ := by
  have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hq2 : 2 ≤ q := hq.two_le
    have hpf : 6 ≤ p.factorial := by
      calc 6 = Nat.factorial 3 := by decide
        _ ≤ p.factorial := Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ q.factorial := Nat.factorial_le hq2
    have hdiv : 1 ≤ (p.factorial * q.factorial) / 2 := by
      have : 12 ≤ p.factorial * q.factorial := by nlinarith
      omega
    exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
  refine (folded_withoutReplacement_uniform_bound hp hq hqp π_in π_out hG ε).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hlog : Real.log (M / δ) ≤ (n : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hsample hε.le
    have hcancel : (1 / ε) * Real.log (M / δ) * ε = Real.log (M / δ) := by
      field_simp [hε.ne']
    linarith
  calc M * Real.exp (-(n : ℝ) * ε)
      ≤ M * Real.exp (-Real.log (M / δ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
    _ = M * (Real.exp (Real.log (M / δ)))⁻¹ := by rw [Real.exp_neg]
    _ = M * (M / δ)⁻¹ := by rw [Real.exp_log (div_pos hM_pos hδ)]
    _ = δ := by field_simp [hM_pos.ne', hδ.ne']

/-- **Non-vacuous PAC regime under `Sampling.GuardedWithoutReplacement`:** for any primes `q < p`,
fixed accuracy `ε ∈ (0, 1]`, and confidence `δ ∈ (0, 1]`, whenever the finite-class PAC threshold
satisfies `(1 / ε) * log (((p! * q!) / 2) / δ) ≤ p²`, there exists a valid without-replacement
sample size `1 ≤ n ≤ p²` and guarded law `S` attaining `folded_withoutReplacement_pac_bound`. -/
theorem folded_withoutReplacement_pac_nonvacuous_regime
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeas : (1 / ε) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
      ((p * p : ℕ) : ℝ)) :
    ∃ (n : ℕ) (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
      1 ≤ n ∧
      n ≤ p * p ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S ∧
      (1 / ε) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ) ∧
      S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal δ := by
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hM_ge6 : (6 : ℝ) ≤ M := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq.two_le
    have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
    dsimp only [M]
    exact_mod_cast (by omega : 6 ≤ (p.factorial * q.factorial) / 2)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (M / δ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h6le : (6 : ℝ) ≤ M / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ M / δ)
    rwa [Real.log_exp] at h
  have hinv_ge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hthresh_ge1 : (1 : ℝ) ≤ (1 / ε) * Real.log (M / δ) := by nlinarith
  let n : ℕ := Nat.ceil ((1 / ε) * Real.log (M / δ))
  have hsample : (1 / ε) * Real.log (M / δ) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := hthresh_ge1.trans hsample
    exact_mod_cast this
  have hn2 : n ≤ p * p := Nat.ceil_le.mpr hfeas
  let S := foldedWithoutReplacementLaw p q π_in π_out n
  have hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S :=
    foldedWithoutReplacementLaw_guarded π_in π_out hn1 hn2
  exact ⟨n, S, hn1, hn2, hG, hsample,
    folded_withoutReplacement_pac_bound hp hq hqp π_in π_out hG hε0 hδ0 hsample⟩

/-- **Concrete PAC non-vacuity at `(p = 17, q = 3)` (`ε = 1 / 2`, `δ = 1 / 2`):**
`(1 / (1 / 2)) * log (((17! * 3!) / 2) / (1 / 2)) < 102 ≤ 289 = 17²`, so
`folded_withoutReplacement_pac_bound` is genuinely non-vacuous well below the full table size. -/
theorem folded_withoutReplacement_pac_nonvacuous_p17_q3
    (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod 3)) :
    ∃ (n : ℕ) (S : Measure (Fin n → (ZMod 17 × ZMod 17) × ZMod 3)),
      1 ≤ n ∧
      n ≤ 17 * 17 ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S ∧
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        (n : ℝ) ∧
      S {d | ∃ h ∈ foldedHypothesisClass 17 3, (∀ i, h (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
  have hp17 : Nat.Prime 17 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hfac : (Nat.factorial 17 * Nat.factorial 3) / 2 = 1067062284288000 := by decide
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt_exp :
      ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < Real.exp 51 := by
    rw [hfac]
    have hexp51 : (2 : ℝ) ^ 51 < Real.exp 51 := by
      rw [show (51 : ℝ) = ((51 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
    have hnum : ((1067062284288000 : ℕ) : ℝ) / (1 / 2 : ℝ) < (2 : ℝ) ^ 51 := by norm_num
    exact hnum.trans hexp51
  have hlog_lt :
      Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < 51 := by
    have hpos : (0 : ℝ) < ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) := by
      rw [hfac]; norm_num
    have h := Real.log_lt_log hpos hlt_exp
    rwa [Real.log_exp] at h
  have hfeas :
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        ((17 * 17 : ℕ) : ℝ) := by
    have h289 : ((17 * 17 : ℕ) : ℝ) = 289 := by norm_num
    rw [h289]
    linarith
  exact folded_withoutReplacement_pac_nonvacuous_regime hp17 hq3 (by omega) π_in π_out
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas

/-- **Conditional exact-recovery upper bound under `Sampling.GuardedWithoutReplacement`:** for any
proved minimum nonzero separation `Δ > 0` around `relabelFoldedTarget π_in π_out` on
`foldedHypothesisClass p q`, whenever `n ≥ (1 / Δ) * log (((p! * q!) / 2) / δ)`, the probability
that ANY incorrect hypothesis fits the training sample is at most `δ`.

**Honest vacuity notice:** Because input transpositions achieve `foldedDisagreeFrac ≤ 4 * q / p² < 4 / p`
(`folded_min_separation_le_four_div_p`, `folded_min_separation_le_four_q_div_sq`), for EVERY prime
pair `q < p` with `17 ≤ p` and every `δ ∈ (0, 1]` the naive global-`Δ` sample-size requirement
exceeds the entire table size `p²` (`folded_naive_wor_exact_recovery_vacuous`), making the
without-replacement exact-recovery specialization vacuous under `n ≤ p²`. For genuinely non-vacuous
without-replacement guarantees at `n ≤ p²`, see `folded_withoutReplacement_pac_bound` and
`folded_withoutReplacement_pac_nonvacuous_regime`. -/
theorem folded_withoutReplacement_exact_recovery_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S)
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
    (hsample : (1 / Δ) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
      (n : ℝ)) :
    S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
        ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by
    rw [Fintype.card_prod, ZMod.card]
    exact Nat.mul_pos hp.pos hp.pos
  have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hq2 : 2 ≤ q := hq.two_le
    have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq2
    have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
    exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
  let H : Finset (ZMod p × ZMod p → ZMod q) := foldedHypothesisFinset p q
  let Hwrong : Finset (ZMod p × ZMod p → ZMod q) :=
    H.filter (fun h => h ≠ relabelFoldedTarget π_in π_out)
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} ⊆
        ⋃ h ∈ Hwrong, {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hne, hfit⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(mem_foldedHypothesisFinset h).mpr hhH, hne⟩) hfit
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hlog : Real.log (M / δ) ≤ (n : ℝ) * Δ := by
    have hmul := mul_le_mul_of_nonneg_right hsample hΔ.le
    have hcancel : (1 / Δ) * Real.log (M / δ) * Δ = Real.log (M / δ) := by
      field_simp [hΔ.ne']
    linarith
  have hexp_le : M * Real.exp (-(n : ℝ) * Δ) ≤ δ := by
    calc M * Real.exp (-(n : ℝ) * Δ)
        ≤ M * Real.exp (-Real.log (M / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
      _ = M * (Real.exp (Real.log (M / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = M * (M / δ)⁻¹ := by rw [Real.exp_log (div_pos hM_pos hδ)]
      _ = δ := by field_simp [hM_pos.ne', hδ.ne']
  calc S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2}
      ≤ S (⋃ h ∈ Hwrong, {d | ∀ i, h (d i).1 = (d i).2}) := measure_mono hsub
    _ ≤ ∑ h ∈ Hwrong, S {d | ∀ i, h (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hmem := Finset.mem_filter.mp hh
        have hΔh := hsep h ((mem_foldedHypothesisFinset h).mp hmem.1) hmem.2
        rw [foldedDisagreeFrac_eq_disagreeFrac] at hΔh
        refine (withoutReplacement_zero_empRisk_le_exp hXpos hG.le_card
          (relabelFoldedTask_deterministic π_in π_out) hG.withoutReplacement h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = (Hwrong.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal (M * Real.exp (-(n : ℝ) * Δ)) := by
        rw [card_foldedHypothesisFinset_prime hp hq hqp,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hexp_le

/-! ### Honest vacuity contrast for the naive global-`Δ` WoR exact-recovery bound -/

/-- **Global minimum-separation upper bound (`Δ ≤ 4 / p`):** for primes `q < p` with `5 ≤ p`,
any uniform lower bound `Δ` on `foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)` over all
incorrect hypotheses `h ∈ foldedHypothesisClass p q` must satisfy `Δ ≤ 4 / p` (witnessed by the
distinct input transposition `Equiv.swap 0 1 * π_in`). -/
theorem folded_min_separation_le_four_div_p
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {Δ : ℝ}
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) :
    Δ ≤ 4 / (p : ℝ) := by
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (1 : ZMod p).val = 1 by
      simpa using (ZMod.val_natCast 1 (n := p)).trans (Nat.mod_eq_of_lt (by omega))] at hv
    omega
  have hne : relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out ≠
      relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out h01
  have hmem : relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out ∈
      foldedHypothesisClass p q := ⟨(Equiv.swap (0 : ZMod p) 1 * π_in, π_out), rfl⟩
  exact (hsep _ hmem hne).trans (foldedDisagreeFrac_inputSwap_le π_in π_out 0 1)

/-- **Tight shift-`q` transposition upper bound (`≤ 4 * q` disagreements):** swapping the two input
tokens at latent positions `0` and `(q : ZMod p)` changes at most `4 * q` entries of
`relabelFoldedTarget π_in π_out` (for every prime pair `q < p`). -/
theorem foldedDisagreeCount_inputSwap_zero_q_le
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    foldedDisagreeCount
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)
        (relabelFoldedTarget π_in π_out) ≤ 4 * q := by
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have hqpos : 0 < q := hq.pos
  have hconj : Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in =
      π_in * Equiv.swap (0 : ZMod p) (q : ZMod p) := by
    rw [swap_mul_eq_mul_swap, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hred :
      foldedDisagreeCount
          (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)
          (relabelFoldedTarget π_in π_out) =
        foldedDisagreeCount (relabelFoldedTarget (Equiv.swap (0 : ZMod p) (q : ZMod p)) 1)
          (foldedTarget p q) := by
    rw [hconj]
    have hout : π_out = π_out * (1 : Equiv.Perm (ZMod q)) := (mul_one π_out).symm
    conv_lhs => arg 1; rw [hout]
    exact foldedDisagreeCount_relabel_mul π_in (Equiv.swap (0 : ZMod p) (q : ZMod p)) π_out 1
  rw [hred]
  set b : ZMod p := (q : ZMod p)
  have hb_val : b.val = q := by
    dsimp only [b]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
  have hb_ne0 : b ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [hb_val, ZMod.val_zero] at hv
    omega
  let D : Finset (ZMod p) :=
    Finset.univ.filter (fun x : ZMod p => foldMod p q (x + b) ≠ foldMod p q x)
  have hA_card : (Finset.univ.filter (fun x : ZMod p => foldMod p q (x + b) = foldMod p q x)).card =
      p - q := by
    rw [card_foldMod_shift_agree p q hndvd b, hb_val]
    simp [hb_ne0]
  have hD_card : D.card = q := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun x : ZMod p => foldMod p q (x + b) = foldMod p q x)
    rw [Finset.card_univ, ZMod.card, hA_card] at hpart
    change (p - q) + D.card = p at hpart
    omega
  let D' : Finset (ZMod p) := D \ {(0 : ZMod p), b}
  let S1 : Finset (ZMod p × ZMod p) := D'.image (fun x => (0, x))
  let S2 : Finset (ZMod p × ZMod p) := D'.image (fun x => (b, x))
  let S3 : Finset (ZMod p × ZMod p) := D'.image (fun x => (x, 0))
  let S4 : Finset (ZMod p × ZMod p) := D'.image (fun x => (x, b))
  let U : Finset (ZMod p × ZMod p) := S1 ∪ S2 ∪ S3 ∪ S4
  have hU_le : U.card ≤ 4 * D'.card := by
    have h1 : S1.card ≤ D'.card := Finset.card_image_le
    have h2 : S2.card ≤ D'.card := Finset.card_image_le
    have h3 : S3.card ≤ D'.card := Finset.card_image_le
    have h4 : S4.card ≤ D'.card := Finset.card_image_le
    have h12 : (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le _ _
    have h123 : (S1 ∪ S2 ∪ S3).card ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
    have h1234 : U.card ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
    omega
  have hfb : foldMod p q b = 0 := by
    unfold foldMod
    rw [hb_val, ZMod.natCast_self]
  have hf0 : foldMod p q (0 : ZMod p) = 0 := by
    simp [foldMod]
  have houtside : ∀ x : ZMod p × ZMod p,
      x ∈ disagreeSet (relabelFoldedTarget (Equiv.swap (0 : ZMod p) b) 1) (foldedTarget p q) →
      x ∈ U ∨ x = (0, 0) ∨ x = (b, b) := by
    rintro ⟨x, y⟩ hxy
    rw [mem_disagreeSet_iff] at hxy
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0; exact Or.inr (Or.inl rfl)
      · by_cases hyb : y = b
        · subst hyb
          exfalso
          apply hxy
          simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, add_comm]
        · left
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, hy0, hyb⟩
          simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hy0 hyb, add_comm] using hxy
    · by_cases hxb : x = b
      · subst hxb
        by_cases hy0 : y = 0
        · subst hy0
          exfalso
          apply hxy
          simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, add_comm]
        · by_cases hyb : y = b
          · subst hyb; exact Or.inr (Or.inr rfl)
          · left
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, hy0, hyb⟩
            have hxy' : foldMod p q y ≠ foldMod p q (y + b) := by
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
                Equiv.swap_apply_of_ne_of_ne hy0 hyb, add_comm] using hxy
            exact hxy'.symm
      · by_cases hy0 : y = 0
        · subst hy0
          left
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, hx0, hxb⟩
          simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hx0 hxb] using hxy
        · by_cases hyb : y = b
          · subst hyb
            left
            refine Finset.mem_union_right _ ?_
            refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, hx0, hxb⟩
            have hxy' : foldMod p q x ≠ foldMod p q (x + b) := by
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
                Equiv.swap_apply_of_ne_of_ne hx0 hxb] using hxy
            exact hxy'.symm
          · exfalso
            apply hxy
            simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
              Equiv.swap_apply_of_ne_of_ne hx0 hxb, Equiv.swap_apply_of_ne_of_ne hy0 hyb]
  by_cases hbb : foldMod p q (b + b) = 0
  · have hsub : disagreeSet (relabelFoldedTarget (Equiv.swap (0 : ZMod p) b) 1) (foldedTarget p q) ⊆
        U := by
      intro p1 hp1
      rcases houtside p1 hp1 with hU | rfl | rfl
      · exact hU
      · exfalso
        rw [mem_disagreeSet_iff] at hp1
        apply hp1
        simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hbb, hf0]
      · exfalso
        rw [mem_disagreeSet_iff] at hp1
        apply hp1
        simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hbb, hf0]
    have hD'_le : D'.card ≤ q := by
      calc D'.card ≤ D.card := Finset.card_le_card Finset.sdiff_subset
        _ = q := hD_card
    calc foldedDisagreeCount (relabelFoldedTarget (Equiv.swap (0 : ZMod p) b) 1) (foldedTarget p q)
        ≤ U.card := Finset.card_le_card hsub
      _ ≤ 4 * D'.card := hU_le
      _ ≤ 4 * q := by omega
  · have hbD : b ∈ D := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ b, ?_⟩
      rw [hfb]
      exact hbb
    have hD'_le : D'.card ≤ q - 1 := by
      have hsubD : D' ⊆ D.erase b := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact Finset.mem_erase.mpr ⟨hx.2.2, hx.1⟩
      calc D'.card ≤ (D.erase b).card := Finset.card_le_card hsubD
        _ = D.card - 1 := Finset.card_erase_of_mem hbD
        _ = q - 1 := by rw [hD_card]
    let V : Finset (ZMod p × ZMod p) := {(0, 0), (b, b)}
    have hsub : disagreeSet (relabelFoldedTarget (Equiv.swap (0 : ZMod p) b) 1) (foldedTarget p q) ⊆
        U ∪ V := by
      intro p1 hp1
      rcases houtside p1 hp1 with hU | rfl | rfl
      · exact Finset.mem_union_left _ hU
      · exact Finset.mem_union_right _ (by simp [V])
      · exact Finset.mem_union_right _ (by simp [V])
    have hV_le : V.card ≤ 2 := by
      calc V.card ≤ ({(b, b)} : Finset (ZMod p × ZMod p)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    calc foldedDisagreeCount (relabelFoldedTarget (Equiv.swap (0 : ZMod p) b) 1) (foldedTarget p q)
        ≤ (U ∪ V).card := Finset.card_le_card hsub
      _ ≤ U.card + V.card := Finset.card_union_le _ _
      _ ≤ 4 * D'.card + 2 := by omega
      _ ≤ 4 * (q - 1) + 2 := by omega
      _ ≤ 4 * q := by omega

/-- **Tight global minimum-separation upper bound (`Δ ≤ 4 * q / p²`):** for primes `q < p` with
`5 ≤ p`, any uniform separation `Δ` on `foldedHypothesisClass p q` satisfies `Δ ≤ 4 * q / p²`
(witnessed by swapping the latent input tokens `0` and `(q : ZMod p)`). -/
theorem folded_min_separation_le_four_q_div_sq
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {Δ : ℝ}
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) :
    Δ ≤ 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
  have hq0 : (0 : ZMod p) ≠ (q : ZMod p) := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hqp] at hv
    have := hq.pos
    omega
  have huv : π_in 0 ≠ π_in (q : ZMod p) := fun h => hq0 (π_in.injective h)
  have hne : relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out ≠
      relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv
  have hmem : relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out ∈
      foldedHypothesisClass p q := ⟨(Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in, π_out), rfl⟩
  have hle : foldedDisagreeFrac
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)
        (relabelFoldedTarget π_in π_out) ≤ 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
    unfold foldedDisagreeFrac
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast foldedDisagreeCount_inputSwap_zero_q_le hp hq hqp π_in π_out
  exact (hsep _ hmem hne).trans hle

/-- **Honest vacuity contrast for the naive global-`Δ` WoR exact-recovery bound (Task 2):**
for EVERY prime pair `q < p` with `17 ≤ p`, any `(π_in, π_out)`, any global separation `Δ > 0`
lower-bounding `foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)` over all incorrect
hypotheses `h ∈ foldedHypothesisClass p q`, and any confidence `δ ∈ (0, 1]`, the naive
global-`Δ` sample-size requirement strictly exceeds the entire table size `p²`:
`p² < (1 / Δ) * log (((p! * q!) / 2) / δ)`. -/
theorem folded_naive_wor_exact_recovery_vacuous
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) :
    ((p * p : ℕ) : ℝ) <
      (1 / Δ) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq_le_pm2 : q ≤ p - 2 := by
    have hp_odd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    rcases hq.eq_two_or_odd with rfl | hq_odd
    · omega
    · omega
  have h55_lt : 2 * 55 ^ q < Nat.factorial p * Nat.factorial q := by
    have hbase : 2 * 55 ^ 15 < Nat.factorial 17 * Nat.factorial 15 := by decide
    by_cases hq15 : 15 ≤ q
    · have hup : ∀ k : ℕ, 15 ≤ k → 2 * 55 ^ k < Nat.factorial (k + 2) * Nat.factorial k := by
        intro k hk
        induction k with
        | zero => omega
        | succ j ih =>
          by_cases hj : j = 14
          · subst hj; exact hbase
          · have hj15 : 15 ≤ j := by omega
            have ih' := ih hj15
            have hstep : 55 ≤ (j + 3) * (j + 1) := by nlinarith
            calc 2 * 55 ^ (j + 1) = 55 * (2 * 55 ^ j) := by ring
              _ < 55 * (Nat.factorial (j + 2) * Nat.factorial j) :=
                  Nat.mul_lt_mul_of_pos_left ih' (by omega)
              _ ≤ ((j + 3) * (j + 1)) * (Nat.factorial (j + 2) * Nat.factorial j) :=
                  Nat.mul_le_mul_right _ hstep
              _ = ((j + 3) * Nat.factorial (j + 2)) * ((j + 1) * Nat.factorial j) := by ring
              _ = Nat.factorial (j + 1 + 2) * Nat.factorial (j + 1) := by
                  rw [show j + 1 + 2 = (j + 2) + 1 by omega,
                    Nat.factorial_succ (j + 2), Nat.factorial_succ j]
      calc 2 * 55 ^ q < Nat.factorial (q + 2) * Nat.factorial q := hup q hq15
        _ ≤ Nat.factorial p * Nat.factorial q :=
            Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))
    · have hdown : ∀ d : ℕ, d ≤ 15 →
          2 * 55 ^ (15 - d) < Nat.factorial 17 * Nat.factorial (15 - d) := by
        intro d hd
        induction d with
        | zero => simpa using hbase
        | succ j ih =>
          have hj : j ≤ 15 := by omega
          have ih' := ih hj
          set m : ℕ := 15 - (j + 1)
          have hm_succ : 15 - j = m + 1 := by omega
          rw [hm_succ] at ih'
          have hmul : (m + 1) * (2 * 55 ^ m) < (m + 1) * (Nat.factorial 17 * Nat.factorial m) := by
            calc (m + 1) * (2 * 55 ^ m)
                ≤ 55 * (2 * 55 ^ m) := Nat.mul_le_mul_right _ (by omega)
              _ = 2 * 55 ^ (m + 1) := by ring
              _ < Nat.factorial 17 * Nat.factorial (m + 1) := ih'
              _ = (m + 1) * (Nat.factorial 17 * Nat.factorial m) := by
                  rw [Nat.factorial_succ m]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
      have hq_eq : 15 - (15 - q) = q := by omega
      have h17 := hdown (15 - q) (by omega)
      rw [hq_eq] at h17
      calc 2 * 55 ^ q < Nat.factorial 17 * Nat.factorial q := h17
        _ ≤ Nat.factorial p * Nat.factorial q :=
            Nat.mul_le_mul_right _ (Nat.factorial_le hp17)
  have heven : 2 ∣ Nat.factorial p * Nat.factorial q :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) (by omega)) _
  have hpow55_lt_M : 55 ^ q < (Nat.factorial p * Nat.factorial q) / 2 := by
    rcases heven with ⟨k, hk⟩
    have : 2 * 55 ^ q < 2 * k := by omega
    rw [hk, Nat.mul_div_cancel_left k (by omega)]
    omega
  have he4_lt55 : Real.exp 4 < 55 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_nonneg 1) (by norm_num)
      _ < 55 := by norm_num
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hM_pos : 0 < M := by
    dsimp only [M]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hpow55_lt_M)
  have hexp4q_lt : Real.exp (4 * (q : ℝ)) < M / δ := by
    have hexp_lt_M : Real.exp (4 * (q : ℝ)) < M := by
      calc Real.exp (4 * (q : ℝ)) = (Real.exp 4) ^ q := by
            rw [mul_comm, ← Real.exp_nat_mul]
        _ < (55 : ℝ) ^ q := pow_lt_pow_left₀ he4_lt55 (Real.exp_nonneg 4) hq.pos.ne'
        _ < M := by dsimp only [M]; exact_mod_cast hpow55_lt_M
    have hM_le : M ≤ M / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    exact lt_of_lt_of_le hexp_lt_M hM_le
  have h4q_lt_log : 4 * (q : ℝ) < Real.log (M / δ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp4q_lt
    rwa [Real.log_exp] at h
  have hΔ_le : Δ ≤ 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) :=
    folded_min_separation_le_four_q_div_sq hp hq hqp (by omega) π_in π_out hsep
  have hinv_ge : ((p : ℝ) * (p : ℝ)) / (4 * (q : ℝ)) ≤ 1 / Δ := by
    rw [div_le_div_iff₀ (by positivity) hΔ, one_mul]
    have hmul := mul_le_mul_of_nonneg_right hΔ_le (by positivity : 0 ≤ (p : ℝ) * (p : ℝ))
    have hcancel : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) * ((p : ℝ) * (p : ℝ)) = 4 * (q : ℝ) := by
      field_simp [hp_pos.ne']
    linarith
  have hpp_eq : ((p * p : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; rfl
  rw [hpp_eq]
  calc (p : ℝ) * (p : ℝ)
      = ((p : ℝ) * (p : ℝ)) / (4 * (q : ℝ)) * (4 * (q : ℝ)) := by
        field_simp [hq_pos.ne']
    _ < ((p : ℝ) * (p : ℝ)) / (4 * (q : ℝ)) * Real.log (M / δ) :=
        mul_lt_mul_of_pos_left h4q_lt_log (by positivity)
    _ ≤ (1 / Δ) * Real.log (M / δ) :=
        mul_le_mul_of_nonneg_right hinv_ge (by linarith)

/-! ### Matching `Ω(p log p)` WithoutReplacement missing-symbol lower bound -/

/-- The finite set of input tokens in `ZMod p` that never appear in any sampled input pair of
dataset `d : Fin n → (ZMod p × ZMod p) × ZMod q`. Depends purely on the observed dataset `d`. -/
def absentInputTokens {p q n : ℕ} [NeZero p] [NeZero q]
    (d : Fin n → (ZMod p × ZMod p) × ZMod q) : Finset (ZMod p) :=
  Finset.univ.filter (fun u : ZMod p => ∀ i : Fin n, (d i).1.1 ≠ u ∧ (d i).1.2 ≠ u)

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos (2 * x))]
  linarith

/-- **Exact negative correlation for without-replacement avoidance of input touch sets:**
for `p ≥ 2`, `t = 2 * p - 1`, and `s ≥ 2 * t - 2 = 4 * p - 4`, avoiding `s` pairs in `p²`
is at most the square of avoiding `t` pairs. -/
theorem descFactorial_inputTouchSet_neg_corr {p n s : ℕ} (hp : 2 ≤ p) (hn : n ≤ p * p)
    (hs1 : 2 * (2 * p - 1) - 2 ≤ s) (hs2 : s ≤ p * p) :
    ((p * p - s).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ) ≤
      (((p * p - (2 * p - 1)).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ^ 2 := by
  let N : ℕ := p * p
  let t : ℕ := 2 * p - 1
  have ht_le : t ≤ N := by
    have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
    dsimp only [N, t]
    omega
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hn
    have ih' := ih hm
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hn))
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, mul_div_mul_comm, mul_pow]
    by_cases hms : m < N - s
    · have hmt : m < N - t := by omega
      have hfac : ((N - s - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) ≤
          (((N - t - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hNm_pos (pow_pos hNm_pos 2)]
        have h1 : ((N - s - m : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hms), Nat.cast_sub hs2]
        have h2 : ((N - t - m : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hmt), Nat.cast_sub ht_le]
        have h3 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm
        rw [h1, h2, h3]
        have hsR : 2 * (t : ℝ) - 2 ≤ (s : ℝ) := by
          have hnat : 2 * t ≤ s + 2 := by omega
          have hR : 2 * (t : ℝ) ≤ (s : ℝ) + 2 := by exact_mod_cast hnat
          linarith
        have h2N : 2 * ((N : ℝ) - (m : ℝ)) ≤ (t : ℝ) ^ 2 := by
          have hN_eq : (N : ℝ) = (p : ℝ) * (p : ℝ) := by exact_mod_cast rfl
          have ht_eq : (t : ℝ) = 2 * (p : ℝ) - 1 := by
            have h1p : 1 ≤ 2 * p := by omega
            simpa [t] using Nat.cast_sub (R := ℝ) h1p
          have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          rw [hN_eq, ht_eq]
          nlinarith
        have hNm0 : 0 ≤ (N : ℝ) - (m : ℝ) := by
          have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
          linarith
        nlinarith
      exact mul_le_mul hfac ih' (by positivity) (by positivity)
    · have hzero : N - s - m = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hms)
      rw [hzero, Nat.cast_zero, zero_div, zero_mul]
      positivity

/-- Exponential lower bound on the without-replacement survival probability of `inputTouchSet u`
for `p ≥ 8` and `2 * n ≤ p²`. -/
theorem descFactorial_inputTouchSet_ge_exp {p n : ℕ} (hp : 8 ≤ p) (hn : 2 * n ≤ p * p) :
    Real.exp (-8 * (n : ℝ) / (p : ℝ)) ≤
      (((p * p - (2 * p - 1)).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
  let N : ℕ := p * p
  let t : ℕ := 2 * p - 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_le : t ≤ N := by
    have h8 : 8 * p ≤ p * p := Nat.mul_le_mul_right p hp
    dsimp only [N, t]
    omega
  have hstep_exp : Real.exp (-8 / (p : ℝ)) ≤ 1 - 4 / (p : ℝ) := by
    have hx1 : 4 / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have h := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 4 / (p : ℝ)) hx1
    simpa [show -2 * (4 / (p : ℝ)) = -8 / (p : ℝ) by ring] using h
  have hpow : (1 - 4 / (p : ℝ)) ^ n ≤
      ((N - t).descFactorial n : ℝ) / (N.descFactorial n : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm2 : 2 * m ≤ N := by omega
      have ih' := ih hm2
      have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by omega))
      have hmt : m < N - t := by
        have h8 : 8 * p ≤ p * p := Nat.mul_le_mul_right p hp
        dsimp only [N, t]
        omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, pow_succ']
      have hfac : 1 - 4 / (p : ℝ) ≤ ((N - t - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) := by
        rw [le_div_iff₀ hNm_pos]
        have h1 : ((N - t - m : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hmt), Nat.cast_sub ht_le]
        have h2 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [h1, h2]
        have hhalf : (p : ℝ) * (p : ℝ) / 2 ≤ (N : ℝ) - (m : ℝ) := by
          have hnat : p * p ≤ 2 * (N - m) := by omega
          have hR : (p : ℝ) * (p : ℝ) ≤ 2 * ((N - m : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [h2] at hR
          linarith
        have htR : (t : ℝ) ≤ 2 * (p : ℝ) := by
          have : t ≤ 2 * p := by dsimp only [t]; omega
          exact_mod_cast this
        have h4 : (t : ℝ) ≤ (4 / (p : ℝ)) * ((N : ℝ) - (m : ℝ)) := by
          calc (t : ℝ) ≤ 2 * (p : ℝ) := htR
            _ = (4 / (p : ℝ)) * ((p : ℝ) * (p : ℝ) / 2) := by field_simp [hp_pos.ne']; ring
            _ ≤ (4 / (p : ℝ)) * ((N : ℝ) - (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
        linarith
      have hbase_nn : 0 ≤ 1 - 4 / (p : ℝ) := by
        have : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        rw [sub_nonneg, div_le_one hp_pos]; linarith
      exact mul_le_mul hfac ih' (pow_nonneg hbase_nn m) (by positivity)
  calc Real.exp (-8 * (n : ℝ) / (p : ℝ))
      = (Real.exp (-8 / (p : ℝ))) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - 4 / (p : ℝ)) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hstep_exp n
    _ ≤ ((N - t).descFactorial n : ℝ) / (N.descFactorial n : ℝ) := hpow

/-- Under `Sampling.WithoutReplacement`, for `p ≥ 17` and `n ≤ (p / 16) * log p`, with probability
at least `1 / 2` at least two input tokens of `ZMod p` never appear in any sampled input pair. -/
theorem folded_withoutReplacement_absent_tokens_ge_two_prob (hp : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S) :
    ENNReal.ofReal (1 / 2) ≤ S {d | 2 ≤ (absentInputTokens d).card} := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_le : 2 * n ≤ p * p := by
    have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
      have h1 : (p : ℝ) ≤ Real.exp (p : ℝ) := by linarith [Real.add_one_le_exp (p : ℝ)]
      have h2 := Real.log_le_log hp_pos h1
      rwa [Real.log_exp] at h2
    have hR : 2 * (n : ℝ) ≤ (p : ℝ) * (p : ℝ) := by nlinarith
    exact_mod_cast hR
  have hn_le : n ≤ p * p := by omega
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  let Ω : Finset (Fin n → ZMod p × ZMod p) := Finset.univ.filter (fun x => Function.Injective x)
  have hΩ_card : Ω.card = (p * p).descFactorial n := by
    rw [← hXcard]; convert card_injective_fin n
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]; exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn_le)
  let absent : ZMod p → (Fin n → ZMod p × ZMod p) → Prop :=
    fun u x => ∀ i : Fin n, x i ∉ inputTouchSet u
  let W : (Fin n → ZMod p × ZMod p) → ℕ :=
    fun x => (Finset.univ.filter (fun u : ZMod p => absent u x)).card
  let q_prob : ℝ := (((p * p - (2 * p - 1)).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))
  have hsingle : ∀ u : ZMod p, ((Ω.filter (fun x => absent u x)).card : ℝ) / (Ω.card : ℝ) = q_prob := by
    intro u
    have hcnt : (Ω.filter (fun x => absent u x)).card = (p * p - (2 * p - 1)).descFactorial n := by
      have heq : Ω.filter (fun x => absent u x) =
          Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p =>
            Function.Injective x ∧ ∀ i, x i ∉ inputTouchSet u) := by ext x; simp [Ω, absent]
      rw [heq, ← hXcard, ← card_inputTouchSet u]
      convert card_injective_fin_avoid n (inputTouchSet u)
    rw [hcnt, hΩ_card]
  have hpair : ∀ u v : ZMod p, u ≠ v →
      ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) / (Ω.card : ℝ) ≤ q_prob ^ 2 := by
    intro u v huv
    let E : Finset (ZMod p × ZMod p) := inputTouchSet u ∪ inputTouchSet v
    have hcnt : (Ω.filter (fun x => absent u x ∧ absent v x)).card =
        (p * p - E.card).descFactorial n := by
      have heq : Ω.filter (fun x => absent u x ∧ absent v x) =
          Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p =>
            Function.Injective x ∧ ∀ i, x i ∉ E) := by
        ext x
        simp only [Ω, absent, E, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, not_or]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ⟨h2 i, h3 i⟩⟩,
          fun ⟨h1, h⟩ => ⟨h1, fun i => (h i).1, fun i => (h i).2⟩⟩
      rw [heq, ← hXcard]; convert card_injective_fin_avoid n E
    have hE_ge : 2 * (2 * p - 1) - 2 ≤ E.card := by
      rw [card_inputTouchSet_union huv]; omega
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    rw [hcnt, hΩ_card]
    exact descFactorial_inputTouchSet_neg_corr (by omega) hn_le hE_ge hE_le
  let μ : ℝ := (p : ℝ) * q_prob
  have hsum1 : ∑ x ∈ Ω, (W x : ℝ) = (Ω.card : ℝ) * μ := by
    have h1 : ∑ x ∈ Ω, (W x : ℝ) =
        ∑ u : ZMod p, ((Ω.filter (fun x => absent u x)).card : ℝ) := by
      have hW_ind : ∀ x, (W x : ℝ) = ∑ u : ZMod p, (if absent u x then (1 : ℝ) else 0) :=
        fun x => by dsimp only [W]; rw [Finset.sum_boole]
      simp_rw [hW_ind]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]
    rw [h1]
    have hterm : ∀ u : ZMod p, ((Ω.filter (fun x => absent u x)).card : ℝ) = (Ω.card : ℝ) * q_prob := by
      intro u; have hs := hsingle u; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    dsimp only [μ]; ring
  have hsum2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) ≤ (Ω.card : ℝ) * (μ + μ ^ 2) := by
    have h2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) =
        ∑ u : ZMod p, ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) := by
      have hWsq : ∀ x, (W x : ℝ) ^ 2 =
          ∑ u : ZMod p, ∑ v : ZMod p, (if absent u x ∧ absent v x then (1 : ℝ) else 0) := by
        intro x
        have hW_ind : (W x : ℝ) = ∑ u : ZMod p, (if absent u x then (1 : ℝ) else 0) := by
          dsimp only [W]; rw [Finset.sum_boole]
        rw [sq, hW_ind, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases hu : absent u x <;> by_cases hv : absent v x <;> simp [hu, hv]
      simp_rw [hWsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
    rw [h2]
    have hinner : ∀ u : ZMod p,
        ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
          (Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2) := by
      intro u
      have hterm : ∀ v : ZMod p,
          ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
            (if v = u then (Ω.card : ℝ) * q_prob else (Ω.card : ℝ) * q_prob ^ 2) := by
        intro v
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte, and_self]
          have hs := hsingle v; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
        · simp only [hvu, ↓reduceIte]
          have hpv := hpair u v (Ne.symm hvu); rw [div_le_iff₀ hΩ_pos] at hpv; linarith
      calc ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
          ≤ ∑ v : ZMod p, (if v = u then (Ω.card : ℝ) * q_prob else (Ω.card : ℝ) * q_prob ^ 2) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ ≤ ∑ v : ZMod p, ((if v = u then (Ω.card : ℝ) * q_prob else 0) +
              (Ω.card : ℝ) * q_prob ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hvu : v = u
            · simp only [hvu, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
            · simp only [hvu, ↓reduceIte, zero_add, le_refl]
        _ = (∑ v : ZMod p, if v = u then (Ω.card : ℝ) * q_prob else 0) +
              ∑ _v : ZMod p, (Ω.card : ℝ) * q_prob ^ 2 := Finset.sum_add_distrib
        _ = (Ω.card : ℝ) * q_prob + (p : ℝ) * ((Ω.card : ℝ) * q_prob ^ 2) := by
            have hcardZ : (Finset.univ : Finset (ZMod p)).card = p := by
              rw [Finset.card_univ, ZMod.card]
            rw [Finset.sum_ite_eq' Finset.univ u,
              ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ u) h),
              Finset.sum_const, hcardZ, nsmul_eq_mul]
        _ = (Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2) := by ring
    calc ∑ u : ZMod p, ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
        ≤ ∑ _u : ZMod p, (Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2) :=
          Finset.sum_le_sum fun u _ => hinner u
      _ = (p : ℝ) * ((Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * (μ + μ ^ 2) := by dsimp only [μ]; ring
  have hμ_ge4 : 4 ≤ μ := by
    have hq_ge : Real.exp (-8 * (n : ℝ) / (p : ℝ)) ≤ q_prob :=
      descFactorial_inputTouchSet_ge_exp (by omega) h2n_le
    have harg : -((1 / 2 : ℝ) * Real.log (p : ℝ)) ≤ -8 * (n : ℝ) / (p : ℝ) := by
      have h1 : 8 * (n : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (p : ℝ) := by
        rw [div_le_iff₀ hp_pos]; linarith
      have hneg : -8 * (n : ℝ) / (p : ℝ) = -(8 * (n : ℝ) / (p : ℝ)) := by ring
      rw [hneg]; linarith
    have hq_sqrt : 1 / Real.sqrt (p : ℝ) ≤ q_prob := by
      calc 1 / Real.sqrt (p : ℝ)
          = Real.exp (-((1 / 2 : ℝ) * Real.log (p : ℝ))) := by
            rw [Real.exp_neg, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hp_pos,
              Real.sqrt_eq_rpow, one_div]
        _ ≤ Real.exp (-8 * (n : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ ≤ q_prob := hq_ge
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have h16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 16 ≤ p by omega)
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h16
    calc (4 : ℝ) ≤ Real.sqrt (p : ℝ) := hsqrt_ge4
      _ = (p : ℝ) * (1 / Real.sqrt (p : ℝ)) := by
          have hsq := Real.mul_self_sqrt hp_pos.le
          have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
          field_simp [hspos.ne']; linarith
      _ ≤ (p : ℝ) * q_prob := mul_le_mul_of_nonneg_left hq_sqrt hp_pos.le
  have hvar : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    have hexpand : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 =
        (∑ x ∈ Ω, (W x : ℝ) ^ 2) - 2 * μ * (∑ x ∈ Ω, (W x : ℝ)) + (Ω.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ x, ((W x : ℝ) - μ) ^ 2 = (W x : ℝ) ^ 2 - 2 * μ * (W x : ℝ) + μ ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum1]; linarith
  let Ωbad : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => W x ≤ 1)
  let Ωgood : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => 2 ≤ W x)
  have hpart_Ω : Ωbad.card + Ωgood.card = Ω.card := by
    have hnot : Ωgood = Ω.filter (fun x => ¬ W x ≤ 1) := by
      ext x; simp only [Ωgood, Finset.mem_filter]
      exact ⟨fun ⟨hx, h2⟩ => ⟨hx, by omega⟩, fun ⟨hx, h1⟩ => ⟨hx, by omega⟩⟩
    rw [hnot]; exact Finset.card_filter_add_card_filter_not _
  have hcheb : (Ωbad.card : ℝ) * (μ - 1) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    calc (Ωbad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _x ∈ Ωbad, (μ - 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ωbad, ((W x : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hw1 : (W x : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hx).2
          have hsq : (μ - 1) ^ 2 ≤ (μ - (W x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith [show ((W x : ℝ) - μ) ^ 2 = (μ - (W x : ℝ)) ^ 2 by ring]
      _ ≤ ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (Ω.card : ℝ) * μ := hvar
  have hhalf_good : (1 / 2 : ℝ) ≤ (Ωgood.card : ℝ) / (Ω.card : ℝ) := by
    have h2μ : 2 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    have hbad2 : 2 * (Ωbad.card : ℝ) ≤ (Ω.card : ℝ) := by
      have h1 : (Ωbad.card : ℝ) * (2 * μ) ≤ (Ω.card : ℝ) * μ :=
        (mul_le_mul_of_nonneg_left h2μ (Nat.cast_nonneg _)).trans hcheb
      nlinarith
    have hpartR : (Ωbad.card : ℝ) + (Ωgood.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart_Ω
    rw [le_div_iff₀ hΩ_pos]; linarith
  have hpre_sub : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} ⊆
      (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | 2 ≤ (absentInputTokens d).card} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hsub_fin : Finset.univ.filter (fun u : ZMod p => absent u x) ⊆
        absentInputTokens (fun i => (x i, relabelFoldedTarget π_in π_out (x i))) := by
      intro u hu
      have hu_abs : absent u x := (Finset.mem_filter.mp hu).2
      rw [absentInputTokens, Finset.mem_filter]
      refine ⟨Finset.mem_univ u, fun i => ?_⟩
      have hui := hu_abs i
      simp only [inputTouchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hui
      exact hui
    exact hx.trans (Finset.card_le_card hsub_fin)
  rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out) hS,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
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
          ((fun x i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
            {d | 2 ≤ (absentInputTokens d).card}) :=
        measure_mono hpre_sub

/-- **Matching `Ω(p log p)` WithoutReplacement missing-symbol lower bound for Task 2:**
for primes `q < p` with `17 ≤ p` and `n ≤ (p / 16) * log p`, with probability at least `1 / 2`
there exists a strictly distinct hypothesis `h ∈ foldedHypothesisClass p q` (`h ≠ f*`) that
agrees 100% with the training sample. -/
theorem folded_withoutReplacement_recovery_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S) :
    ENNReal.ofReal (1 / 2) ≤
      S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} := by
  have hreal_zero : S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out) hS,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
        2 ≤ (absentInputTokens d).card ∧ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} ⊆
      {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
        ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h2, hreal⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (absentInputTokens d).card)
    refine ⟨relabelFoldedTarget (Equiv.swap u v * π_in) π_out,
      ⟨(Equiv.swap u v * π_in, π_out), rfl⟩,
      inputSwap_relabelFoldedTarget_ne hp hq hqp (by omega) π_in π_out huv, ?_⟩
    intro i
    rw [hreal i]
    have hu_not : (d i).1 ∉ inputTouchSet u := by
      have hu' := (Finset.mem_filter.mp hu).2 i
      simp [inputTouchSet, hu'.1, hu'.2]
    have hv_not : (d i).1 ∉ inputTouchSet v := by
      have hv' := (Finset.mem_filter.mp hv).2 i
      simp [inputTouchSet, hv'.1, hv'.2]
    exact inputSwap_agrees_outside_touchSet π_in π_out hu_not hv_not
  have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod q | 2 ≤ (absentInputTokens d).card} ⊆
      {d | 2 ≤ (absentInputTokens d).card ∧
          ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} ∪
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by
    intro d hd
    by_cases hr : ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1
    · exact Or.inl ⟨hd, hr⟩
    · exact Or.inr hr
  calc ENNReal.ofReal (1 / 2)
      ≤ S {d | 2 ≤ (absentInputTokens d).card} :=
        folded_withoutReplacement_absent_tokens_ge_two_prob hp17 π_in π_out hn_small hS
    _ ≤ S ({d | 2 ≤ (absentInputTokens d).card ∧
              ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} ∪
            {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1}) := measure_mono hcov
    _ ≤ S {d | 2 ≤ (absentInputTokens d).card ∧
              ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} +
          S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := measure_union_le _ _
    _ = S {d | 2 ≤ (absentInputTokens d).card ∧
              ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by rw [hreal_zero, add_zero]
    _ ≤ S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} := measure_mono hsub

/-- **Zero-error ERM exact recovery corollary under `Sampling.GuardedWithoutReplacement`:**
any learner `erm d ∈ foldedHypothesisClass p q` that fits realizable samples recovers
`relabelFoldedTarget π_in π_out` with probability at least `1 - δ`. -/
theorem folded_withoutReplacement_erm_exact_recovery_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) S)
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
    (hsample : (1 / Δ) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
      (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm d (d i).1 = (d i).2) :
    S {d | erm d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ := by
  have hfull : S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out)
      hG.withoutReplacement,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
        (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
          erm d ≠ relabelFoldedTarget π_in π_out} ⊆
      {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
        ∀ i, h (d i).1 = (d i).2} := fun d ⟨hreal, hne⟩ =>
    ⟨erm d, herm_mem d, hne, herm_fit d hreal⟩
  have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod q | erm d ≠ relabelFoldedTarget π_in π_out} ⊆
      {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
            erm d ≠ relabelFoldedTarget π_in π_out} ∪
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by
    intro d hd
    by_cases hr : ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1
    · exact Or.inl ⟨hr, hd⟩
    · exact Or.inr hr
  calc S {d | erm d ≠ relabelFoldedTarget π_in π_out}
      ≤ S ({d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm d ≠ relabelFoldedTarget π_in π_out} ∪
            {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1}) := measure_mono hcov
    _ ≤ S {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
            erm d ≠ relabelFoldedTarget π_in π_out} +
          S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := measure_union_le _ _
    _ = S {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
            erm d ≠ relabelFoldedTarget π_in π_out} := by rw [hfull, add_zero]
    _ ≤ S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} := measure_mono hsub
    _ ≤ ENNReal.ofReal δ :=
        folded_withoutReplacement_exact_recovery_bound hp hq hqp π_in π_out hG hΔ hδ hsep hsample

end Regime1WithoutReplacement

/-! ## Section 3: Regime 2 — `Sampling.IID` & Dominance of `WithoutReplacement` over `IID` -/

section Regime2IID

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- One-example population law for relabelled folded modular addition: uniform input pair
`(a, b) ∈ ZMod p × ZMod p` labelled deterministically by `relabelFoldedTask π_in π_out`. -/
def foldedIidExampleLaw (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Measure ((ZMod p × ZMod p) × ZMod q) :=
  (uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask π_in π_out

/-- `n`-sample IID dataset law for relabelled folded modular addition. -/
def foldedIidDatasetLaw (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    Measure (Fin n → (ZMod p × ZMod p) × ZMod q) :=
  StatLean.StatisticalLearning.sampleLaw (foldedIidExampleLaw p q π_in π_out) n

instance instIsProbabilityMeasureFoldedIidExampleLaw
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    IsProbabilityMeasure (foldedIidExampleLaw p q π_in π_out) := by
  unfold foldedIidExampleLaw
  infer_instance

instance instIsProbabilityMeasureFoldedIidDatasetLaw
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    IsProbabilityMeasure (foldedIidDatasetLaw p q π_in π_out n) := by
  unfold foldedIidDatasetLaw StatLean.StatisticalLearning.sampleLaw
  have : IsProbabilityMeasure (foldedIidExampleLaw p q π_in π_out) :=
    instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out
  infer_instance

theorem foldedIidExampleLaw_eq_map
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    foldedIidExampleLaw p q π_in π_out =
      (uniformOn (Set.univ : Set (ZMod p × ZMod p))).map
        (fun x => (x, relabelFoldedTarget π_in π_out x)) := by
  unfold foldedIidExampleLaw relabelFoldedTask
  exact Measure.compProd_deterministic (measurable_of_countable _)

theorem foldedIidDatasetLaw_eq_map
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    foldedIidDatasetLaw p q π_in π_out n =
      (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p))).map
        (fun x i => (x i, relabelFoldedTarget π_in π_out (x i))) := by
  unfold foldedIidDatasetLaw StatLean.StatisticalLearning.sampleLaw
  rw [foldedIidExampleLaw_eq_map]
  refine Measure.pi_eq fun s hs => ?_
  have hmeas_map : Measurable (fun (x : Fin n → ZMod p × ZMod p) (i : Fin n) =>
      (x i, relabelFoldedTarget π_in π_out (x i))) := measurable_of_countable _
  rw [Measure.map_apply hmeas_map (.univ_pi hs)]
  have hpre : (fun (x : Fin n → ZMod p × ZMod p) (i : Fin n) =>
        (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i =>
        (fun y : ZMod p × ZMod p => (y, relabelFoldedTarget π_in π_out y)) ⁻¹' s i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (hs i)]

theorem foldedIidExampleLaw_disagree_eq
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (h : ZMod p × ZMod p → ZMod q) :
    foldedIidExampleLaw p q π_in π_out {z | h z.1 ≠ z.2} =
      ENNReal.ofReal (foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) := by
  rw [foldedIidExampleLaw_eq_map,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet,
    foldedDisagreeFrac_eq_disagreeFrac]
  have hpre : (fun x : ZMod p × ZMod p => (x, relabelFoldedTarget π_in π_out x)) ⁻¹'
      {z | h z.1 ≠ z.2} = {x | h x ≠ relabelFoldedTarget π_in π_out x} := by ext x; simp
  rw [hpre]
  exact taskDist_uniformOn_eq_disagreeFrac h (relabelFoldedTarget π_in π_out)

theorem foldedIidExampleLaw_agree_eq
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (h : ZMod p × ZMod p → ZMod q) :
    foldedIidExampleLaw p q π_in π_out {z | h z.1 = z.2} =
      ENNReal.ofReal (1 - foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) := by
  have hcompl : {z : (ZMod p × ZMod p) × ZMod q | h z.1 = z.2} =
      {z : (ZMod p × ZMod p) × ZMod q | h z.1 ≠ z.2}ᶜ := by ext z; simp
  rw [hcompl, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
    foldedIidExampleLaw_disagree_eq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (foldedDisagreeFrac_nonneg h (relabelFoldedTarget π_in π_out))]

/-- **Exact single-hypothesis IID survival probability for Task 2:**
`Pr_{d ~ IID}[∀ i, h (d i).1 = (d i).2] = (1 - foldedDisagreeFrac h f*) ^ n`. -/
theorem folded_iid_zero_empErr_eq
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    (h : ZMod p × ZMod p → ZMod q) :
    foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} =
      ENNReal.ofReal ((1 - foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) ^ n) := by
  have hpi : {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} =
      Set.univ.pi (fun _ : Fin n => {z : (ZMod p × ZMod p) × ZMod q | h z.1 = z.2}) := by
    ext d; simp
  unfold foldedIidDatasetLaw StatLean.StatisticalLearning.sampleLaw
  rw [hpi, Measure.pi_pi]
  simp_rw [foldedIidExampleLaw_agree_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn : 0 ≤ 1 - foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) :=
    sub_nonneg.mpr (foldedDisagreeFrac_le_one h (relabelFoldedTarget π_in π_out))
  rw [ENNReal.ofReal_pow hnn]

/-- Exponential upper bound on single-hypothesis IID survival probability for Task 2. -/
theorem folded_iid_zero_empErr_le_exp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    (h : ZMod p × ZMod p → ZMod q) :
    foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))) := by
  rw [folded_iid_zero_empErr_eq]
  exact ENNReal.ofReal_le_ofReal
    (pow_one_sub_le_exp (foldedDisagreeFrac_le_one h (relabelFoldedTarget π_in π_out)) n)

/-- **Dominance of `Sampling.WithoutReplacement` over `Sampling.IID` for Task 2:** for every
hypothesis `h` and `n ≤ p²`, without-replacement survival is at most IID survival. -/
theorem folded_withoutReplacement_le_iid_zero_empErr
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ} (hn : n ≤ p * p)
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S)
    (h : ZMod p × ZMod p → ZMod q) :
    S {d | ∀ i, h (d i).1 = (d i).2} ≤
      foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} := by
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by
    rw [hXcard]; exact Nat.mul_pos (NeZero.pos p) (NeZero.pos p)
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  rw [withoutReplacement_zero_empRisk_eq hnX (relabelFoldedTask_deterministic π_in π_out) hS h,
    folded_iid_zero_empErr_eq, foldedDisagreeFrac_eq_disagreeFrac]
  exact ENNReal.ofReal_le_ofReal
    (descFactorial_div_le_pow hXpos (disagreeCount_le_card h (relabelFoldedTarget π_in π_out)) hnX)

/-- **Strict dominance of `Sampling.WithoutReplacement` over `Sampling.IID` for Task 2:** whenever
`2 ≤ n ≤ p²` and `1 ≤ foldedDisagreeCount h f* < p²`, without-replacement survival is strictly
smaller than IID survival. -/
theorem folded_withoutReplacement_lt_iid_zero_empErr
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn2 : 2 ≤ n) (hn : n ≤ p * p)
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S)
    (h : ZMod p × ZMod p → ZMod q)
    (hpos_d : 1 ≤ foldedDisagreeCount h (relabelFoldedTarget π_in π_out))
    (hlt_d : foldedDisagreeCount h (relabelFoldedTarget π_in π_out) < p * p) :
    S {d | ∀ i, h (d i).1 = (d i).2} <
      foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} := by
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by
    rw [hXcard]; exact lt_of_lt_of_le (by omega) hlt_d.le
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  rw [withoutReplacement_zero_empRisk_eq hnX (relabelFoldedTask_deterministic π_in π_out) hS h,
    folded_iid_zero_empErr_eq, foldedDisagreeFrac_eq_disagreeFrac]
  set N : ℕ := Fintype.card (ZMod p × ZMod p)
  set k : ℕ := disagreeCount h (relabelFoldedTarget π_in π_out)
  have hk_pos_nat : 1 ≤ k := hpos_d
  have hk_lt : k < N := hXcard.symm ▸ hlt_d
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hXpos
  have hbase_pos : 0 < 1 - (k : ℝ) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hNR]; exact_mod_cast hk_lt
  have hlt_real : ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) <
      (1 - (k : ℝ) / (N : ℝ)) ^ n := by
    have hstep : ∀ m : ℕ, 2 ≤ m → m ≤ N →
        ((N - k).descFactorial m : ℝ) / (N.descFactorial m : ℝ) <
          (1 - (k : ℝ) / (N : ℝ)) ^ m := by
      intro m hm2 hmN
      induction m with
      | zero => omega
      | succ j ih =>
        have hjN : j ≤ N := Nat.le_of_succ_le hmN
        have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hmN))
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_comm, pow_succ']
        by_cases hj1 : j = 1
        · subst hj1
          have h1eq : ((N - k).descFactorial 1 : ℝ) / (N.descFactorial 1 : ℝ) =
              1 - (k : ℝ) / (N : ℝ) := by
            simp only [Nat.descFactorial_one]
            rw [Nat.cast_sub hk_lt.le, sub_div, div_self hNR.ne']
          rw [h1eq, pow_one]
          refine mul_lt_mul_of_pos_right ?_ hbase_pos
          by_cases h1lt : 1 < N - k
          · rw [div_lt_iff₀ hNj_pos]
            have h1 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hk_lt.le, Nat.cast_one]
            have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [h1, h2]
            have hmul : (1 - (k : ℝ) / (N : ℝ)) * ((N : ℝ) - 1) =
                (N : ℝ) - (k : ℝ) - 1 + (k : ℝ) / (N : ℝ) := by field_simp [hNR.ne']; ring
            rw [hmul]
            have hk_pos : (0 : ℝ) < (k : ℝ) / (N : ℝ) :=
              div_pos (Nat.cast_pos.mpr (by omega : 0 < k)) hNR
            linarith
          · have hz : N - k - 1 = 0 := by omega
            rw [hz, Nat.cast_zero, zero_div]; exact hbase_pos
        · have hj2 : 2 ≤ j := by omega
          have ih' := ih hj2 hjN
          have hfac_le : ((N - k - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ 1 - (k : ℝ) / (N : ℝ) := by
            by_cases hjk : j < N - k
            · rw [div_le_iff₀ hNj_pos]
              have h1 : ((N - k - j : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) - (j : ℝ) := by
                rw [Nat.cast_sub (Nat.le_of_lt hjk), Nat.cast_sub hk_lt.le]
              have h2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hjN
              rw [h1, h2]
              have hmul : (1 - (k : ℝ) / (N : ℝ)) * ((N : ℝ) - (j : ℝ)) =
                  (N : ℝ) - (k : ℝ) - (j : ℝ) + ((k : ℝ) * (j : ℝ)) / (N : ℝ) := by
                field_simp [hNR.ne']; ring
              rw [hmul]
              have hnn : 0 ≤ ((k : ℝ) * (j : ℝ)) / (N : ℝ) := by positivity
              linarith
            · have hz : N - k - j = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hjk)
              rw [hz, Nat.cast_zero, zero_div]; exact hbase_pos.le
          calc ((N - k - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) *
                (((N - k).descFactorial j : ℝ) / (N.descFactorial j : ℝ))
              ≤ (1 - (k : ℝ) / (N : ℝ)) *
                (((N - k).descFactorial j : ℝ) / (N.descFactorial j : ℝ)) :=
                mul_le_mul_of_nonneg_right hfac_le (by positivity)
            _ < (1 - (k : ℝ) / (N : ℝ)) * (1 - (k : ℝ) / (N : ℝ)) ^ j :=
                mul_lt_mul_of_pos_left ih' hbase_pos
    exact hstep n hn2 hnX
  exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos hbase_pos n)).mpr hlt_real

/-- **Finite-class IID uniform generalization bound for Task 2:**
`Pr_IID[∃ h ∈ foldedHypothesisClass p q, empErr = 0 ∧ foldedDisagreeFrac h f* > ε]`
`≤ ((p! * q!) / 2) * exp (-n * ε)`. -/
theorem folded_iid_uniform_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    (ε : ℝ) :
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
  let H : Finset (ZMod p × ZMod p → ZMod q) := foldedHypothesisFinset p q
  let Hbad : Finset (ZMod p × ZMod p → ZMod q) :=
    H.filter (fun h => ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
            ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ⊆
        ⋃ h ∈ Hbad, {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hfit, hbad⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(mem_foldedHypothesisFinset h).mpr hhH, hbad⟩) hfit
  calc foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)}
      ≤ foldedIidDatasetLaw p q π_in π_out n (⋃ h ∈ Hbad, {d | ∀ i, h (d i).1 = (d i).2}) :=
        measure_mono hsub
    _ ≤ ∑ h ∈ Hbad, foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hbad, ENNReal.ofReal (Real.exp (-(n : ℝ) * ε)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hbad : ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) :=
          (Finset.mem_filter.mp hh).2
        refine (folded_iid_zero_empErr_le_exp π_in π_out n h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = (Hbad.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
        rw [card_foldedHypothesisFinset_prime hp hq hqp,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Exact-recovery upper bound under `Sampling.IID` for Task 2:** for any proved minimum
nonzero separation `Δ > 0` on `foldedHypothesisClass p q` and
`n ≥ (1 / Δ) * log (((p! * q!) / 2) / δ)`, the probability that ANY incorrect hypothesis fits
an IID sample is at most `δ`. -/
theorem folded_iid_exact_recovery_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
    (hsample : (1 / Δ) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
      (n : ℝ)) :
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hq2 : 2 ≤ q := hq.two_le
    have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq2
    have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
    exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
  let H : Finset (ZMod p × ZMod p → ZMod q) := foldedHypothesisFinset p q
  let Hwrong : Finset (ZMod p × ZMod p → ZMod q) :=
    H.filter (fun h => h ≠ relabelFoldedTarget π_in π_out)
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} ⊆
        ⋃ h ∈ Hwrong, {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hne, hfit⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(mem_foldedHypothesisFinset h).mpr hhH, hne⟩) hfit
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hlog : Real.log (M / δ) ≤ (n : ℝ) * Δ := by
    have hmul := mul_le_mul_of_nonneg_right hsample hΔ.le
    have hcancel : (1 / Δ) * Real.log (M / δ) * Δ = Real.log (M / δ) := by field_simp [hΔ.ne']
    linarith
  have hexp_le : M * Real.exp (-(n : ℝ) * Δ) ≤ δ := by
    calc M * Real.exp (-(n : ℝ) * Δ)
        ≤ M * Real.exp (-Real.log (M / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
      _ = M * (Real.exp (Real.log (M / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = M * (M / δ)⁻¹ := by rw [Real.exp_log (div_pos hM_pos hδ)]
      _ = δ := by field_simp [hM_pos.ne', hδ.ne']
  calc foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2}
      ≤ foldedIidDatasetLaw p q π_in π_out n (⋃ h ∈ Hwrong, {d | ∀ i, h (d i).1 = (d i).2}) :=
        measure_mono hsub
    _ ≤ ∑ h ∈ Hwrong, foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hmem := Finset.mem_filter.mp hh
        have hΔh := hsep h ((mem_foldedHypothesisFinset h).mp hmem.1) hmem.2
        refine (folded_iid_zero_empErr_le_exp π_in π_out n h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ = (Hwrong.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal (M * Real.exp (-(n : ℝ) * Δ)) := by
        rw [card_foldedHypothesisFinset_prime hp hq hqp,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hexp_le

/-- **Explicit unconditional IID exact recovery bound** instantiating `Δ = 2 / p²` (via
`two_div_sq_le_foldedDisagreeFrac_of_ne`): for primes `q < p` and
`n ≥ (p² / 2) * log (((p! * q!) / 2) / δ)`, IID exact recovery succeeds with probability `≥ 1 - δ`. -/
theorem folded_iid_exact_recovery_explicit
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsample : ((p : ℝ) * (p : ℝ) / 2) *
        Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ)) :
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hΔ : (0 : ℝ) < 2 / ((p : ℝ) * (p : ℝ)) := by positivity
  have h1Δ : 1 / (2 / ((p : ℝ) * (p : ℝ))) = (p : ℝ) * (p : ℝ) / 2 := by
    field_simp [hp_pos.ne']
  exact folded_iid_exact_recovery_bound hp hq hqp π_in π_out n hΔ hδ
    (fun h hh hne => two_div_sq_le_foldedDisagreeFrac_of_ne hp.two_le hh ⟨(π_in, π_out), rfl⟩ hne)
    (h1Δ.symm ▸ hsample)

/-! ### Matching `Ω(p log p)` IID missing-symbol lower bound -/

/-- Exact negative correlation for IID avoidance of input touch sets (`t = 2p - 1`, `s ≥ 4p - 4`). -/
theorem iid_inputTouchSet_neg_corr {p n s : ℕ} (hp : 2 ≤ p)
    (hs1 : 2 * (2 * p - 1) - 2 ≤ s) (hs2 : s ≤ p * p) :
    (1 - (s : ℝ) / ((p * p : ℕ) : ℝ)) ^ n ≤
      ((1 - ((2 * p - 1 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n) ^ 2 := by
  let N : ℕ := p * p
  let t : ℕ := 2 * p - 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hbase_nn : 0 ≤ 1 - (s : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hs2
  have h1 : 1 - (s : ℝ) / (N : ℝ) ≤ (1 - (t : ℝ) / (N : ℝ)) ^ 2 := by
    have ht_eq : (t : ℝ) = 2 * (p : ℝ) - 1 := by
      simpa [t] using Nat.cast_sub (R := ℝ) (show 1 ≤ 2 * p by omega)
    have hsR : 2 * (t : ℝ) - 2 ≤ (s : ℝ) := by
      have hnat : 2 * t ≤ s + 2 := by omega
      have hR : 2 * (t : ℝ) ≤ (s : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    have hN_eq : (N : ℝ) = (p : ℝ) * (p : ℝ) := by exact_mod_cast rfl
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2N : 2 * (N : ℝ) ≤ (t : ℝ) ^ 2 := by rw [hN_eq, ht_eq]; nlinarith
    have hmul : (1 - (s : ℝ) / (N : ℝ)) * (N : ℝ) ^ 2 ≤
        ((1 - (t : ℝ) / (N : ℝ)) ^ 2) * (N : ℝ) ^ 2 := by
      have hL : (1 - (s : ℝ) / (N : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - (s : ℝ) * (N : ℝ) := by
        field_simp [hN_pos.ne']
      have hR : ((1 - (t : ℝ) / (N : ℝ)) ^ 2) * (N : ℝ) ^ 2 =
          (N : ℝ) ^ 2 - 2 * (t : ℝ) * (N : ℝ) + (t : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']; ring
      rw [hL, hR]; nlinarith
    exact le_of_mul_le_mul_right hmul (pow_pos hN_pos 2)
  calc (1 - (s : ℝ) / (N : ℝ)) ^ n
      ≤ ((1 - (t : ℝ) / (N : ℝ)) ^ 2) ^ n := pow_le_pow_left₀ hbase_nn h1 n
    _ = ((1 - (t : ℝ) / (N : ℝ)) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

/-- Under `foldedIidDatasetLaw p q π_in π_out n`, for `p ≥ 17` and `n ≤ (p / 8) * log p`, with
probability at least `1 / 2` at least two input tokens of `ZMod p` never appear in any sampled
input pair. -/
theorem folded_iid_absent_tokens_ge_two_prob (hp : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ)) :
    ENNReal.ofReal (1 / 2) ≤
      foldedIidDatasetLaw p q π_in π_out n {d | 2 ≤ (absentInputTokens d).card} := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  let Ω : Finset (Fin n → ZMod p × ZMod p) := Finset.univ
  have hΩ_card : Ω.card = (p * p) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, hXcard, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩ_card]; positivity
  let absent : ZMod p → (Fin n → ZMod p × ZMod p) → Prop :=
    fun u x => ∀ i : Fin n, x i ∉ inputTouchSet u
  let W : (Fin n → ZMod p × ZMod p) → ℕ :=
    fun x => (Finset.univ.filter (fun u : ZMod p => absent u x)).card
  have hcard_avoid : ∀ E : Finset (ZMod p × ZMod p),
      (Ω.filter (fun x => ∀ i, x i ∉ E)).card = (p * p - E.card) ^ n := by
    intro E
    have heq : Fintype.card {x : Fin n → ZMod p × ZMod p // ∀ i, x i ∉ E} =
        Fintype.card (Fin n → {a : ZMod p × ZMod p // a ∉ E}) :=
      Fintype.card_congr
        { toFun := fun x => fun i => ⟨x.1 i, x.2 i⟩
          invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsub : Fintype.card {a : ZMod p × ZMod p // a ∉ E} = p * p - E.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hXcard]
    change (Finset.univ.filter (fun x : Fin n → ZMod p × ZMod p => ∀ i, x i ∉ E)).card = _
    rw [← Fintype.card_subtype, heq, Fintype.card_fun, hsub, Fintype.card_fin]
  have hfrac_avoid : ∀ E : Finset (ZMod p × ZMod p),
      ((Ω.filter (fun x => ∀ i, x i ∉ E)).card : ℝ) / (Ω.card : ℝ) =
        (1 - (E.card : ℝ) / ((p * p : ℕ) : ℝ)) ^ n := by
    intro E
    rw [hcard_avoid E, hΩ_card, Nat.cast_pow, Nat.cast_pow, ← div_pow]
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    have hpp_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    rw [Nat.cast_sub hE_le, sub_div, div_self hpp_pos.ne']
  let q_prob : ℝ := (1 - ((2 * p - 1 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n
  have hsingle : ∀ u : ZMod p,
      ((Ω.filter (fun x => absent u x)).card : ℝ) / (Ω.card : ℝ) = q_prob := fun u => by
    rw [hfrac_avoid (inputTouchSet u), card_inputTouchSet u]
  have hpair : ∀ u v : ZMod p, u ≠ v →
      ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) / (Ω.card : ℝ) ≤ q_prob ^ 2 := by
    intro u v huv
    let E : Finset (ZMod p × ZMod p) := inputTouchSet u ∪ inputTouchSet v
    have heq : Ω.filter (fun x => absent u x ∧ absent v x) = Ω.filter (fun x => ∀ i, x i ∉ E) := by
      ext x
      simp only [Finset.mem_filter, absent, E, Finset.mem_union, not_or]
      exact ⟨fun ⟨hx, h1, h2⟩ => ⟨hx, fun i => ⟨h1 i, h2 i⟩⟩,
        fun ⟨hx, h⟩ => ⟨hx, fun i => (h i).1, fun i => (h i).2⟩⟩
    have hE_ge : 2 * (2 * p - 1) - 2 ≤ E.card := by
      rw [card_inputTouchSet_union huv]; omega
    have hE_le : E.card ≤ p * p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    rw [heq, hfrac_avoid E]
    exact iid_inputTouchSet_neg_corr (by omega) hE_ge hE_le
  let μ : ℝ := (p : ℝ) * q_prob
  have hsum1 : ∑ x ∈ Ω, (W x : ℝ) = (Ω.card : ℝ) * μ := by
    have h1 : ∑ x ∈ Ω, (W x : ℝ) =
        ∑ u : ZMod p, ((Ω.filter (fun x => absent u x)).card : ℝ) := by
      have hW_ind : ∀ x, (W x : ℝ) = ∑ u : ZMod p, (if absent u x then (1 : ℝ) else 0) :=
        fun x => by dsimp only [W]; rw [Finset.sum_boole]
      simp_rw [hW_ind]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]
    rw [h1]
    have hterm : ∀ u : ZMod p, ((Ω.filter (fun x => absent u x)).card : ℝ) = (Ω.card : ℝ) * q_prob := by
      intro u; have hs := hsingle u; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    dsimp only [μ]; ring
  have hsum2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) ≤ (Ω.card : ℝ) * (μ + μ ^ 2) := by
    have h2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) =
        ∑ u : ZMod p, ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) := by
      have hWsq : ∀ x, (W x : ℝ) ^ 2 =
          ∑ u : ZMod p, ∑ v : ZMod p, (if absent u x ∧ absent v x then (1 : ℝ) else 0) := by
        intro x
        have hW_ind : (W x : ℝ) = ∑ u : ZMod p, (if absent u x then (1 : ℝ) else 0) := by
          dsimp only [W]; rw [Finset.sum_boole]
        rw [sq, hW_ind, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases hu : absent u x <;> by_cases hv : absent v x <;> simp [hu, hv]
      simp_rw [hWsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
    rw [h2]
    have hinner : ∀ u : ZMod p,
        ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
          (Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2) := by
      intro u
      have hterm : ∀ v : ZMod p,
          ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ) ≤
            (if v = u then (Ω.card : ℝ) * q_prob else (Ω.card : ℝ) * q_prob ^ 2) := by
        intro v
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte, and_self]
          have hs := hsingle v; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
        · simp only [hvu, ↓reduceIte]
          have hpv := hpair u v (Ne.symm hvu); rw [div_le_iff₀ hΩ_pos] at hpv; linarith
      calc ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
          ≤ ∑ v : ZMod p, (if v = u then (Ω.card : ℝ) * q_prob else (Ω.card : ℝ) * q_prob ^ 2) :=
            Finset.sum_le_sum fun v _ => hterm v
        _ ≤ ∑ v : ZMod p, ((if v = u then (Ω.card : ℝ) * q_prob else 0) +
              (Ω.card : ℝ) * q_prob ^ 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hvu : v = u
            · simp only [hvu, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
            · simp only [hvu, ↓reduceIte, zero_add, le_refl]
        _ = (∑ v : ZMod p, if v = u then (Ω.card : ℝ) * q_prob else 0) +
              ∑ _v : ZMod p, (Ω.card : ℝ) * q_prob ^ 2 := Finset.sum_add_distrib
        _ = (Ω.card : ℝ) * q_prob + (p : ℝ) * ((Ω.card : ℝ) * q_prob ^ 2) := by
            have hcardZ : (Finset.univ : Finset (ZMod p)).card = p := by
              rw [Finset.card_univ, ZMod.card]
            rw [Finset.sum_ite_eq' Finset.univ u,
              ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ u) h),
              Finset.sum_const, hcardZ, nsmul_eq_mul]
        _ = (Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2) := by ring
    calc ∑ u : ZMod p, ∑ v : ZMod p, ((Ω.filter (fun x => absent u x ∧ absent v x)).card : ℝ)
        ≤ ∑ _u : ZMod p, (Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2) :=
          Finset.sum_le_sum fun u _ => hinner u
      _ = (p : ℝ) * ((Ω.card : ℝ) * (q_prob + (p : ℝ) * q_prob ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * (μ + μ ^ 2) := by dsimp only [μ]; ring
  have hμ_ge4 : 4 ≤ μ := by
    have hq_ge : Real.exp (-4 * (n : ℝ) / (p : ℝ)) ≤ q_prob := by
      have h2p : 2 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        have : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      have hexp1 : Real.exp (-4 / (p : ℝ)) ≤ 1 - 2 / (p : ℝ) := by
        have h := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 2 / (p : ℝ)) h2p
        simpa [show -2 * (2 / (p : ℝ)) = -4 / (p : ℝ) by ring] using h
      have h12 : 1 - 2 / (p : ℝ) ≤ 1 - ((2 * p - 1 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) := by
        have hle : ((2 * p - 1 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) ≤ 2 / (p : ℝ) := by
          rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hp_pos hp_pos) hp_pos]
          have hsub : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ 2 * p by omega)
          rw [hsub]; nlinarith
        linarith
      calc Real.exp (-4 * (n : ℝ) / (p : ℝ))
          = (Real.exp (-4 / (p : ℝ))) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - ((2 * p - 1 : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n :=
            pow_le_pow_left₀ (Real.exp_nonneg _) (hexp1.trans h12) n
    have harg : -((1 / 2 : ℝ) * Real.log (p : ℝ)) ≤ -4 * (n : ℝ) / (p : ℝ) := by
      have h1 : 4 * (n : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (p : ℝ) := by
        rw [div_le_iff₀ hp_pos]; linarith
      have hneg : -4 * (n : ℝ) / (p : ℝ) = -(4 * (n : ℝ) / (p : ℝ)) := by ring
      rw [hneg]; linarith
    have hq_sqrt : 1 / Real.sqrt (p : ℝ) ≤ q_prob := by
      calc 1 / Real.sqrt (p : ℝ)
          = Real.exp (-((1 / 2 : ℝ) * Real.log (p : ℝ))) := by
            rw [Real.exp_neg, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hp_pos,
              Real.sqrt_eq_rpow, one_div]
        _ ≤ Real.exp (-4 * (n : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr harg
        _ ≤ q_prob := hq_ge
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have h16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 16 ≤ p by omega)
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 16 := by norm_num
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h16
    calc (4 : ℝ) ≤ Real.sqrt (p : ℝ) := hsqrt_ge4
      _ = (p : ℝ) * (1 / Real.sqrt (p : ℝ)) := by
          have hsq := Real.mul_self_sqrt hp_pos.le
          have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
          field_simp [hspos.ne']; linarith
      _ ≤ (p : ℝ) * q_prob := mul_le_mul_of_nonneg_left hq_sqrt hp_pos.le
  have hvar : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    have hexpand : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 =
        (∑ x ∈ Ω, (W x : ℝ) ^ 2) - 2 * μ * (∑ x ∈ Ω, (W x : ℝ)) + (Ω.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ x, ((W x : ℝ) - μ) ^ 2 = (W x : ℝ) ^ 2 - 2 * μ * (W x : ℝ) + μ ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum1]; linarith
  let Ωbad : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => W x ≤ 1)
  let Ωgood : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => 2 ≤ W x)
  have hpart_Ω : Ωbad.card + Ωgood.card = Ω.card := by
    have hnot : Ωgood = Ω.filter (fun x => ¬ W x ≤ 1) := by
      ext x; simp only [Ωgood, Finset.mem_filter]
      exact ⟨fun ⟨hx, h2⟩ => ⟨hx, by omega⟩, fun ⟨hx, h1⟩ => ⟨hx, by omega⟩⟩
    rw [hnot]; exact Finset.card_filter_add_card_filter_not _
  have hcheb : (Ωbad.card : ℝ) * (μ - 1) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    calc (Ωbad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _x ∈ Ωbad, (μ - 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Ωbad, ((W x : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hw1 : (W x : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hx).2
          have hsq : (μ - 1) ^ 2 ≤ (μ - (W x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith [show ((W x : ℝ) - μ) ^ 2 = (μ - (W x : ℝ)) ^ 2 by ring]
      _ ≤ ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (Ω.card : ℝ) * μ := hvar
  have hhalf_good : (1 / 2 : ℝ) ≤ (Ωgood.card : ℝ) / (Ω.card : ℝ) := by
    have h2μ : 2 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    have hbad2 : 2 * (Ωbad.card : ℝ) ≤ (Ω.card : ℝ) := by
      have h1 : (Ωbad.card : ℝ) * (2 * μ) ≤ (Ω.card : ℝ) * μ :=
        (mul_le_mul_of_nonneg_left h2μ (Nat.cast_nonneg _)).trans hcheb
      nlinarith
    have hpartR : (Ωbad.card : ℝ) + (Ωgood.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart_Ω
    rw [le_div_iff₀ hΩ_pos]; linarith
  have hpre_sub : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} ⊆
      (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | 2 ≤ (absentInputTokens d).card} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hsub_fin : Finset.univ.filter (fun u : ZMod p => absent u x) ⊆
        absentInputTokens (fun i => (x i, relabelFoldedTarget π_in π_out (x i))) := by
      intro u hu
      have hu_abs : absent u x := (Finset.mem_filter.mp hu).2
      rw [absentInputTokens, Finset.mem_filter]
      refine ⟨Finset.mem_univ u, fun i => ?_⟩
      have hui := hu_abs i
      simp only [inputTouchSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hui
      exact hui
    exact hx.trans (Finset.card_le_card hsub_fin)
  rw [foldedIidDatasetLaw_eq_map, pi_uniformOn_eq_uniformOn,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  have hprob_good :
      uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p)) {x | 2 ≤ W x} =
        ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := by
    have hset : {x : Fin n → ZMod p × ZMod p | 2 ≤ W x} = (Ωgood : Set _) := by
      ext x; simp [Ωgood, Ω]
    rw [uniformOn_univ, hset, Measure.count_apply_finset, Fintype.card_fun, hXcard,
      Fintype.card_fin, ← hΩ_card, ENNReal.ofReal_div_of_pos hΩ_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal ((Ωgood.card : ℝ) / (Ω.card : ℝ)) := ENNReal.ofReal_le_ofReal hhalf_good
    _ = uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p)) {x | 2 ≤ W x} := hprob_good.symm
    _ ≤ uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p))
          ((fun x i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
            {d | 2 ≤ (absentInputTokens d).card}) :=
        measure_mono hpre_sub

/-- **Matching `Ω(p log p)` IID missing-symbol lower bound for Task 2:** for primes `q < p` with
`17 ≤ p` and `n ≤ (p / 8) * log p`, with probability at least `1 / 2` under
`foldedIidDatasetLaw p q π_in π_out n` there exists a strictly distinct hypothesis
`h ∈ foldedHypothesisClass p q` (`h ≠ f*`) that fits the training sample 100%. -/
theorem folded_iid_recovery_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ)) :
    ENNReal.ofReal (1 / 2) ≤
      foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} := by
  have hreal_zero : foldedIidDatasetLaw p q π_in π_out n
      {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [foldedIidDatasetLaw_eq_map,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
        2 ≤ (absentInputTokens d).card ∧ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} ⊆
      {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
        ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h2, hreal⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (absentInputTokens d).card)
    refine ⟨relabelFoldedTarget (Equiv.swap u v * π_in) π_out,
      ⟨(Equiv.swap u v * π_in, π_out), rfl⟩,
      inputSwap_relabelFoldedTarget_ne hp hq hqp (by omega) π_in π_out huv, ?_⟩
    intro i
    rw [hreal i]
    have hu_not : (d i).1 ∉ inputTouchSet u := by
      have hu' := (Finset.mem_filter.mp hu).2 i
      simp [inputTouchSet, hu'.1, hu'.2]
    have hv_not : (d i).1 ∉ inputTouchSet v := by
      have hv' := (Finset.mem_filter.mp hv).2 i
      simp [inputTouchSet, hv'.1, hv'.2]
    exact inputSwap_agrees_outside_touchSet π_in π_out hu_not hv_not
  have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod q | 2 ≤ (absentInputTokens d).card} ⊆
      {d | 2 ≤ (absentInputTokens d).card ∧
          ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} ∪
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by
    intro d hd
    by_cases hr : ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1
    · exact Or.inl ⟨hd, hr⟩
    · exact Or.inr hr
  calc ENNReal.ofReal (1 / 2)
      ≤ foldedIidDatasetLaw p q π_in π_out n {d | 2 ≤ (absentInputTokens d).card} :=
        folded_iid_absent_tokens_ge_two_prob hp17 π_in π_out hn_small
    _ ≤ foldedIidDatasetLaw p q π_in π_out n
          ({d | 2 ≤ (absentInputTokens d).card ∧
              ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} ∪
            {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1}) := measure_mono hcov
    _ ≤ foldedIidDatasetLaw p q π_in π_out n
            {d | 2 ≤ (absentInputTokens d).card ∧
              ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} +
          foldedIidDatasetLaw p q π_in π_out n
            {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := measure_union_le _ _
    _ = foldedIidDatasetLaw p q π_in π_out n
            {d | 2 ≤ (absentInputTokens d).card ∧
              ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by rw [hreal_zero, add_zero]
    _ ≤ foldedIidDatasetLaw p q π_in π_out n
          {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} := measure_mono hsub

end Regime2IID

/-! ## Section 4: Regime 3 — `Sampling.Contaminated` (`Sampling.GuardedContaminated`) -/

section Regime3Contaminated

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Number of empirical 0-1 errors made by folded hypothesis `h` on dataset `d`. -/
def foldedEmpErrCount {n : ℕ} (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (h : ZMod p × ZMod p → ZMod q) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => h (d i).1 ≠ (d i).2)).card

/-- Empirical 0-1 (Hamming) error rate of folded hypothesis `h` on dataset `d`. -/
def foldedEmpErrRate {n : ℕ} (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    (h : ZMod p × ZMod p → ZMod q) : ℝ :=
  (foldedEmpErrCount d h : ℝ) / (n : ℝ)

/-- **`n`-sample Huber contamination TV bound for Task 2:** under
`Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S`,
`tvDist (foldedIidDatasetLaw p q π_in π_out n) S ≤ n * ε`. -/
theorem folded_contaminated_tv_le
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S) :
    Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n) S ≤ (n : ℝ≥0∞) * ε := by
  have := hG.prob_clean
  have := hG.prob_noise
  rw [hG.contaminated]
  exact tvDist_pi_huber_le (foldedIidExampleLaw p q π_in π_out) Q hG.eps_le_one n

/-- **Robust min-Hamming-error recovery upper bound under Huber contamination (`ε ≤ Δ / 6`):**
for primes `q < p`, any separation threshold `Δ > 0`, contamination rate `ε ≤ Δ / 6`,
`0 < δ ≤ 1`, and sample size `n ≥ (18 / Δ) * log (2 * ((p! * q!) / 2) / δ)`
(which is `O((p log p + q log q + log (1 / δ)) / Δ)`), with probability at least `1 - δ` every
hypothesis `h ∈ foldedHypothesisClass p q` with `foldedDisagreeFrac h f* ≥ Δ` has strictly higher
empirical Hamming error than `relabelFoldedTarget π_in π_out`. -/
theorem folded_contaminated_minEmpErr_recovery_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hε : ε ≤ ENNReal.ofReal (Δ / 6))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : (18 / Δ) *
        Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ)) :
    S {d | ∃ h ∈ foldedHypothesisClass p q,
        Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
        foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal δ := by
  by_cases hΔ1 : Δ ≤ 1
  · have := hG.prob_clean
    have := hG.prob_noise
    have := hG.isProbabilityMeasure_mixture
    set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
    have hM_ge6 : (6 : ℝ) ≤ M := by
      have hp3 : 3 ≤ p := by have := hq.two_le; omega
      have hq2 : 2 ≤ q := hq.two_le
      have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
      have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq2
      have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
      dsimp only [M]
      exact_mod_cast (by omega : 6 ≤ (p.factorial * q.factorial) / 2)
    have hM_pos : 0 < M := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * M / δ) := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h12 : (12 : ℝ) ≤ 2 * M / δ := by rw [le_div_iff₀ hδ0]; nlinarith
      have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 2 * M / δ)
      rwa [Real.log_exp] at h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h18 : (18 : ℝ) ≤ 18 / Δ := by rw [le_div_iff₀ hΔ]; linarith
      nlinarith
    set ρ_ε : Measure ((ZMod p × ZMod p) × ZMod q) :=
      (1 - ε) • foldedIidExampleLaw p q π_in π_out + ε • Q
    have hS_eq : S = StatLean.StatisticalLearning.sampleLaw ρ_ε n := hG.contaminated
    set e : ℝ := ε.toReal
    have he_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG.eps_le_one
    have he_le : e ≤ Δ / 6 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hε
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have h1e_ge : (5 / 6 : ℝ) ≤ 1 - e := by linarith
    let m : ℕ := Nat.floor ((n : ℝ) * Δ / 3)
    have hm_le : (m : ℝ) ≤ (n : ℝ) * Δ / 3 := Nat.floor_le (by positivity)
    have hm_lt : (n : ℝ) * Δ / 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    let H : Finset (ZMod p × ZMod p → ZMod q) := foldedHypothesisFinset p q
    let Hfar : Finset (ZMod p × ZMod p → ZMod q) :=
      H.filter (fun h => Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
    let errSet : (ZMod p × ZMod p → ZMod q) → Set ((ZMod p × ZMod p) × ZMod q) :=
      fun h => {z | h z.1 ≠ z.2}
    have hcount_eq : ∀ (h : ZMod p × ZMod p → ZMod q)
        (d : Fin n → (ZMod p × ZMod p) × ZMod q),
        foldedEmpErrCount d h = OpenTheory.BinomialTail.count (errSet h) d := by
      intro h d
      unfold foldedEmpErrCount OpenTheory.BinomialTail.count OpenTheory.BinomialTail.hits errSet
      congr 1; ext i; simp
    have hsub :
        {d : Fin n → (ZMod p × ZMod p) × ZMod q |
            ∃ h ∈ foldedHypothesisClass p q,
              Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
              foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} ⊆
          {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelFoldedTarget π_in π_out)) d} ∪
            ⋃ h ∈ Hfar, {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m} := by
      rintro d ⟨h, hhH, hΔh, hrate⟩
      have hcnt : foldedEmpErrCount d h ≤ foldedEmpErrCount d (relabelFoldedTarget π_in π_out) := by
        unfold foldedEmpErrRate at hrate
        exact_mod_cast (div_le_div_iff_of_pos_right hn_pos).mp hrate
      rw [hcount_eq, hcount_eq] at hcnt
      by_cases hm_star :
          m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelFoldedTarget π_in π_out)) d
      · exact Or.inl hm_star
      · refine Or.inr ?_
        have hhmem : h ∈ Hfar :=
          Finset.mem_filter.mpr ⟨(mem_foldedHypothesisFinset h).mpr hhH, hΔh⟩
        have hle_m : OpenTheory.BinomialTail.count (errSet h) d ≤ m := by omega
        exact Set.mem_biUnion hhmem hle_m
    have hlog2_gt : (2 / 3 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have hlog2_lt : Real.log 2 ≤ (3 / 4 : ℝ) := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have hstar_bound :
        S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelFoldedTarget π_in π_out)) d} ≤
          ENNReal.ofReal (δ / 2) := by
      rw [hS_eq]
      have hr_star_le : ρ_ε.real (errSet (relabelFoldedTarget π_in π_out)) ≤ e := by
        have hclean0 : foldedIidExampleLaw p q π_in π_out
            (errSet (relabelFoldedTarget π_in π_out)) = 0 := by
          rw [foldedIidExampleLaw_disagree_eq, foldedDisagreeFrac_self, ENNReal.ofReal_zero]
        have hle : ρ_ε (errSet (relabelFoldedTarget π_in π_out)) ≤ ε := by
          simp only [ρ_ε, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hclean0, mul_zero,
            zero_add]
          calc ε * Q (errSet (relabelFoldedTarget π_in π_out)) ≤ ε * 1 :=
                mul_le_mul_of_nonneg_left prob_le_one zero_le
            _ = ε := mul_one ε
        exact ENNReal.toReal_mono he_top hle
      have hch := sampleLaw_count_ge_le_chernoff (D := ρ_ε) (n := n) (k := m + 1)
        (E := errSet (relabelFoldedTarget π_in π_out)) (Set.toFinite _).measurableSet
        (t := 2) (by norm_num)
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      set r_s : ℝ := ρ_ε.real (errSet (relabelFoldedTarget π_in π_out))
      have hr_s_nn : 0 ≤ r_s := measureReal_nonneg
      have h1r : 1 - r_s + r_s * 2 = 1 + r_s := by ring
      have hpow_le : (1 + r_s) ^ n ≤ Real.exp ((n : ℝ) * r_s) := by
        have h1 : 1 + r_s ≤ Real.exp r_s := by linarith [Real.add_one_le_exp r_s]
        calc (1 + r_s) ^ n ≤ (Real.exp r_s) ^ n := pow_le_pow_left₀ (by linarith) h1 n
          _ = Real.exp ((n : ℝ) * r_s) := (Real.exp_nat_mul _ n).symm
      have h2pow : (2 : ℝ) ^ (m + 1) = Real.exp (((m : ℝ) + 1) * Real.log 2) := by
        rw [← Nat.cast_add_one, ← Real.log_pow, Real.exp_log (by positivity)]
      have harg_le : (n : ℝ) * r_s - ((m : ℝ) + 1) * Real.log 2 ≤ -Real.log (2 / δ) := by
        have h1 : (n : ℝ) * r_s ≤ (n : ℝ) * Δ / 6 := by nlinarith [hr_star_le, he_le]
        have h2 : 2 * ((n : ℝ) * Δ) / 9 ≤ ((m : ℝ) + 1) * Real.log 2 := by
          calc 2 * ((n : ℝ) * Δ) / 9 = ((n : ℝ) * Δ / 3) * (2 / 3) := by ring
            _ ≤ ((m : ℝ) + 1) * Real.log 2 :=
                mul_le_mul hm_lt.le hlog2_gt (by norm_num) (by positivity)
        have h3 : Real.log (2 / δ) ≤ (n : ℝ) * Δ / 18 := by
          have hlog_cmp : Real.log (2 / δ) ≤ Real.log (2 * M / δ) := by
            refine Real.log_le_log (div_pos (by norm_num) hδ0) ?_
            rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith
          have hmul := mul_le_mul_of_nonneg_right hsample hΔ.le
          have hcancel : (18 / Δ) * Real.log (2 * M / δ) * Δ = 18 * Real.log (2 * M / δ) := by
            field_simp [hΔ.ne']
          linarith
        linarith
      calc (1 - r_s + r_s * 2) ^ n / 2 ^ (m + 1)
          = (1 + r_s) ^ n / Real.exp (((m : ℝ) + 1) * Real.log 2) := by rw [h1r, h2pow]
        _ ≤ Real.exp ((n : ℝ) * r_s) / Real.exp (((m : ℝ) + 1) * Real.log 2) :=
            div_le_div_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * r_s - ((m : ℝ) + 1) * Real.log 2) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr harg_le
        _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
        _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
        _ = δ / 2 := by field_simp [hδ0.ne']
    have hfar_bound :
        ∑ h ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m} ≤
          ENNReal.ofReal (δ / 2) := by
      have hterm : ∀ h ∈ Hfar,
          S {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m} ≤
            ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ / 6)) := by
        intro h hh
        have hΔh : Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) :=
          (Finset.mem_filter.mp hh).2
        have hrh_ge : (5 / 6 : ℝ) * Δ ≤ ρ_ε.real (errSet h) := by
          have hle : (1 - ε) * foldedIidExampleLaw p q π_in π_out (errSet h) ≤ ρ_ε (errSet h) := by
            simp only [ρ_ε, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
            exact le_self_add
          have hreal := ENNReal.toReal_mono (measure_ne_top ρ_ε _) hle
          rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hG.eps_le_one ENNReal.one_ne_top,
            ENNReal.toReal_one, foldedIidExampleLaw_disagree_eq,
            ENNReal.toReal_ofReal (foldedDisagreeFrac_nonneg h _)] at hreal
          have hmul : (5 / 6 : ℝ) * Δ ≤
              (1 - e) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) :=
            mul_le_mul h1e_ge hΔh hΔ.le (by linarith)
          exact hmul.trans hreal
        rw [hS_eq, OpenTheory.BinomialTail.sampleLaw_count_le (Set.toFinite _).measurableSet m]
        set rh : ℝ := ρ_ε.real (errSet h)
        have hrh_mem : rh ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
        have hch := binomCdf_le_witness (n := n) (k := m) hrh_mem
          (t := 1 / 2) ⟨by norm_num, by norm_num⟩
        refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
        have hbase : 1 - rh + rh * (1 / 2) = 1 - (1 / 2 : ℝ) * rh := by ring
        have hpow : (1 - (1 / 2 : ℝ) * rh) ^ n ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * rh) := by
          have h1 := pow_one_sub_le_exp (x := (1 / 2 : ℝ) * rh) (by linarith [hrh_mem.2]) n
          rw [show -(n : ℝ) * ((1 / 2 : ℝ) * rh) = -(1 / 2 : ℝ) * (n : ℝ) * rh by ring] at h1
          exact h1
        have h2m : (1 / 2 : ℝ) ^ m = (Real.exp ((m : ℝ) * Real.log 2))⁻¹ := by
          rw [one_div, inv_pow, ← Real.log_pow, Real.exp_log (by positivity)]
        have harg : -(1 / 2 : ℝ) * (n : ℝ) * rh + (m : ℝ) * Real.log 2 ≤ -(n : ℝ) * Δ / 6 := by
          have h1 : -(1 / 2 : ℝ) * (n : ℝ) * rh ≤ -(5 / 12 : ℝ) * (n : ℝ) * Δ := by nlinarith
          have h2 : (m : ℝ) * Real.log 2 ≤ (n : ℝ) * Δ / 4 := by
            calc (m : ℝ) * Real.log 2
                ≤ ((n : ℝ) * Δ / 3) * (3 / 4) :=
                  mul_le_mul hm_le hlog2_lt (Real.log_nonneg (by norm_num)) (by positivity)
              _ = (n : ℝ) * Δ / 4 := by ring
          linarith
        calc (1 - rh + rh * (1 / 2)) ^ n / (1 / 2) ^ m
            = (1 - (1 / 2 : ℝ) * rh) ^ n * Real.exp ((m : ℝ) * Real.log 2) := by
                rw [hbase, h2m, div_inv_eq_mul]
          _ ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * rh) * Real.exp ((m : ℝ) * Real.log 2) :=
                mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
          _ = Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * rh + (m : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(n : ℝ) * Δ / 6) := Real.exp_le_exp.mpr harg
      have hexp_le : M * Real.exp (-(n : ℝ) * Δ / 6) ≤ δ / 2 := by
        have hlog_le : Real.log (2 * M / δ) ≤ (n : ℝ) * Δ / 6 := by
          have hmul := mul_le_mul_of_nonneg_right hsample hΔ.le
          have hcancel : (18 / Δ) * Real.log (2 * M / δ) * Δ = 18 * Real.log (2 * M / δ) := by
            field_simp [hΔ.ne']
          linarith
        calc M * Real.exp (-(n : ℝ) * Δ / 6)
            ≤ M * Real.exp (-Real.log (2 * M / δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
          _ = M * (Real.exp (Real.log (2 * M / δ)))⁻¹ := by rw [Real.exp_neg]
          _ = M * (2 * M / δ)⁻¹ := by rw [Real.exp_log (div_pos (by positivity) hδ0)]
          _ = δ / 2 := by field_simp [hM_pos.ne', hδ0.ne']
      calc ∑ h ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m}
          ≤ ∑ _h ∈ Hfar, ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ / 6)) := Finset.sum_le_sum hterm
        _ = (Hfar.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ / 6)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * Δ / 6)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
        _ = ENNReal.ofReal (M * Real.exp (-(n : ℝ) * Δ / 6)) := by
            rw [card_foldedHypothesisFinset_prime hp hq hqp,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hexp_le
    calc S {d | ∃ h ∈ foldedHypothesisClass p q,
              Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
              foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)}
        ≤ S ({d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelFoldedTarget π_in π_out)) d} ∪
              ⋃ h ∈ Hfar, {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m}) := measure_mono hsub
      _ ≤ S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelFoldedTarget π_in π_out)) d} +
            S (⋃ h ∈ Hfar, {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m}) :=
          measure_union_le _ _
      _ ≤ S {d | m + 1 ≤ OpenTheory.BinomialTail.count (errSet (relabelFoldedTarget π_in π_out)) d} +
            ∑ h ∈ Hfar, S {d | OpenTheory.BinomialTail.count (errSet h) d ≤ m} :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hstar_bound hfar_bound
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  · have hempty :
        {d : Fin n → (ZMod p × ZMod p) × ZMod q |
            ∃ h ∈ foldedHypothesisClass p q,
              Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
              foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro h _ hΔh _
      linarith [foldedDisagreeFrac_le_one h (relabelFoldedTarget π_in π_out)]
    rw [hempty, measure_empty]
    exact zero_le

/-- **Explicit `O((p log p + q log q + log (2 / δ)) / Δ)` min-Hamming-error ERM corollary under
Huber contamination (`ε ≤ Δ / 6`):** any minimum-empirical-error ERM over `foldedHypothesisClass p q`
achieves population risk `< Δ` with probability at least `1 - δ`. -/
theorem folded_contaminated_erm_recovery_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hε : ε ≤ ENNReal.ofReal (Δ / 6))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : (18 / Δ) * ((p : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (q : ℝ) +
        Real.log (2 / δ)) ≤ (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q)
    (herm_min : ∀ d, ∀ h ∈ foldedHypothesisClass p q,
      foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d h) :
    S {d | Δ ≤ foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal δ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlog_le :
      Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
        (p : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (q : ℝ) + Real.log (2 / δ) := by
    have hM_le : (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) ≤
        (p : ℝ) ^ p * (q : ℝ) ^ q := by
      have hnat : (Nat.factorial p * Nat.factorial q) / 2 ≤ p ^ p * q ^ q := by
        calc (Nat.factorial p * Nat.factorial q) / 2
            ≤ Nat.factorial p * Nat.factorial q := Nat.div_le_self _ 2
          _ ≤ p ^ p * q ^ q := Nat.mul_le_mul (factorial_le_pow_self p) (factorial_le_pow_self q)
      exact_mod_cast hnat
    have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
      have hp3 : 3 ≤ p := by have := hq.two_le; omega
      have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
      have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq.two_le
      have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
      exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
    have hprod_le : 2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ ≤
        ((p : ℝ) ^ p * (q : ℝ) ^ q) * (2 / δ) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hδ0.le
      nlinarith
    calc Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ)
        ≤ Real.log (((p : ℝ) ^ p * (q : ℝ) ^ q) * (2 / δ)) :=
          Real.log_le_log (by positivity) hprod_le
      _ = Real.log ((p : ℝ) ^ p * (q : ℝ) ^ q) + Real.log (2 / δ) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log ((p : ℝ) ^ p) + Real.log ((q : ℝ) ^ q) + Real.log (2 / δ) := by
          rw [Real.log_mul (by positivity) (by positivity)]
      _ = (p : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (q : ℝ) + Real.log (2 / δ) := by
          rw [Real.log_pow, Real.log_pow]
  have hsample' :
      (18 / Δ) * Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
        (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans hsample
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          Δ ≤ foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} ⊆
        {d | ∃ h ∈ foldedHypothesisClass p q,
          Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
          foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} :=
    fun d hd => ⟨erm d, herm_mem d, hd, herm_min d _ ⟨(π_in, π_out), rfl⟩⟩
  exact (measure_mono hsub).trans
    (folded_contaminated_minEmpErr_recovery_bound hp hq hqp π_in π_out hG hΔ hε hδ0 hδ1 hsample')

/-- **Constructive Huber contamination indistinguishability at `ε ≥ 4 / p`:**
for primes `q < p` with `5 ≤ p`, any `(π_in, π_out)`, and `4 / p ≤ ε ≤ 1`, there exist explicit
probability noise laws `Q₁, Q₂` supported on the disagreement set of `Equiv.swap 0 1 * π_in`
such that the contaminated 1-sample mixtures coincide identically. -/
theorem folded_contaminated_breakdown_exists_indistinguishable
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {ε : ℝ≥0∞} (hε_lo : ENNReal.ofReal (4 / (p : ℝ)) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      Q₁ ((disagreeSet (relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out)
        (relabelFoldedTarget π_in π_out) : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 ∧
      Q₂ ((disagreeSet (relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out)
        (relabelFoldedTarget π_in π_out) : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 ∧
      (1 - ε) • foldedIidExampleLaw p q π_in π_out + ε • Q₁ =
        (1 - ε) • foldedIidExampleLaw p q (Equiv.swap (0 : ZMod p) 1 * π_in) π_out + ε • Q₂ := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (0 : ZMod p) 1 * π_in
  let f₁ := relabelFoldedTarget π_in π_out
  let f₂ := relabelFoldedTarget π₂ π_out
  let D : Finset (ZMod p × ZMod p) := disagreeSet f₂ f₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (1 : ZMod p).val = 1 by
      simpa using (ZMod.val_natCast 1 (n := p)).trans (Nat.mod_eq_of_lt (by omega))] at hv
    omega
  have hne : f₂ ≠ f₁ := inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out h01
  have hD_nonempty : (D : Set (ZMod p × ZMod p)).Nonempty := by
    by_contra hempty
    apply hne
    funext x
    by_contra hx
    exact hempty ⟨x, Finset.mem_coe.mpr (mem_disagreeSet_iff.mpr hx)⟩
  have hD_card_pos : 0 < D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD_nonempty)
  have hD_card_ne0 : (D.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_card_pos)
  have hD_card_top : (D.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D.card
  let φ₁ : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod q := fun x => (x, f₁ x)
  let φ₂ : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod q := fun x => (x, f₂ x)
  have hprob_uD : IsProbabilityMeasure (uniformOn (D : Set (ZMod p × ZMod p))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hD_nonempty
  let μ₁ : Measure ((ZMod p × ZMod p) × ZMod q) := (uniformOn (D : Set _)).map φ₁
  let μ₂ : Measure ((ZMod p × ZMod p) × ZMod q) := (uniformOn (D : Set _)).map φ₂
  have hprob_μ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob_uD
  have hprob_μ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob_uD
  let δ₀ : ℝ≥0∞ := ENNReal.ofReal (foldedDisagreeFrac f₂ f₁)
  have hδ₀_eq : δ₀ = (D.card : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
    dsimp only [δ₀, foldedDisagreeFrac, foldedDisagreeCount, disagreeCount]
    have hpp_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp.pos hp.pos)
    rw [← Nat.cast_mul, ENNReal.ofReal_div_of_pos hpp_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hδ₀_le : δ₀ ≤ ε :=
    (ENNReal.ofReal_le_ofReal (foldedDisagreeFrac_inputSwap_le π_in π_out 0 1)).trans hε_lo
  have hε_ne0 : ε ≠ 0 := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 / (p : ℝ)) :=
      ENNReal.ofReal_pos.mpr (div_pos (by norm_num) hp_pos)
    exact ne_of_gt (lt_of_lt_of_le hpos hε_lo)
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε_hi
  let ρ_agree : Measure ((ZMod p × ZMod p) × ZMod q) :=
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))).restrict (D : Set _)ᶜ).map φ₁
  have hdecomp : ∀ (π' : Equiv.Perm (ZMod p))
      (hagree : ∀ x, x ∉ (D : Set (ZMod p × ZMod p)) → relabelFoldedTarget π' π_out x = f₁ x),
      foldedIidExampleLaw p q π' π_out =
        ρ_agree + δ₀ • (uniformOn (D : Set (ZMod p × ZMod p))).map
          (fun x => (x, relabelFoldedTarget π' π_out x)) := by
    intro π' hagree
    let φ' : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod q :=
      fun x => (x, relabelFoldedTarget π' π_out x)
    ext A hA
    rw [foldedIidExampleLaw_eq_map, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.restrict_apply (measurable_of_countable _ hA)]
    have hDmeas : MeasurableSet (D : Set (ZMod p × ZMod p)) := (Set.toFinite _).measurableSet
    have hsplit : uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A) =
        uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)ᶜ) +
          uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)) := by
      have h := measure_inter_add_sdiff (φ' ⁻¹' A) hDmeas
        (μ := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      rw [Set.sdiff_eq, add_comm] at h; exact h.symm
    have hpart1 : φ' ⁻¹' A ∩ (D : Set _)ᶜ = φ₁ ⁻¹' A ∩ (D : Set _)ᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, φ', φ₁]
      exact ⟨fun ⟨hx, hnotD⟩ => ⟨by rwa [← hagree x hnotD], hnotD⟩,
        fun ⟨hx, hnotD⟩ => ⟨by rwa [hagree x hnotD], hnotD⟩⟩
    have hpart2 : uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)) =
        δ₀ * uniformOn (D : Set (ZMod p × ZMod p)) (φ' ⁻¹' A) := by
      rw [uniformOn_univ, hXcard, hδ₀_eq, uniformOn, cond_apply hDmeas,
        Measure.count_apply_finset, div_eq_mul_inv, div_eq_mul_inv,
        Set.inter_comm (↑D : Set (ZMod p × ZMod p))]
      calc Measure.count (φ' ⁻¹' A ∩ (D : Set _)) * ((p * p : ℕ) : ℝ≥0∞)⁻¹
          = ((D.card : ℝ≥0∞) * (D.card : ℝ≥0∞)⁻¹) *
              (((p * p : ℕ) : ℝ≥0∞)⁻¹ * Measure.count (φ' ⁻¹' A ∩ (D : Set _))) := by
            rw [ENNReal.mul_inv_cancel hD_card_ne0 hD_card_top, one_mul, mul_comm]
        _ = ((D.card : ℝ≥0∞) * ((p * p : ℕ) : ℝ≥0∞)⁻¹) *
              ((D.card : ℝ≥0∞)⁻¹ * Measure.count (φ' ⁻¹' A ∩ (D : Set _))) := by ring
    rw [hsplit, hpart1, hpart2]
  have hρ₁ : foldedIidExampleLaw p q π_in π_out = ρ_agree + δ₀ • μ₁ :=
    hdecomp π_in (fun _ _ => rfl)
  have hρ₂ : foldedIidExampleLaw p q π₂ π_out = ρ_agree + δ₀ • μ₂ :=
    hdecomp π₂ (fun x hx => by
      by_contra hne_x
      exact hx (Finset.mem_coe.mpr (mem_disagreeSet_iff.mpr hne_x)))
  let w : ℝ≥0∞ := (1 - ε) * δ₀ / ε
  have hw_le : w ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hε_ne0) (Or.inl hε_top), one_mul]
    calc (1 - ε) * δ₀ ≤ 1 * δ₀ := mul_le_mul_of_nonneg_right tsub_le_self zero_le
      _ = δ₀ := one_mul δ₀
      _ ≤ ε := hδ₀_le
  have hεw : ε * w = (1 - ε) * δ₀ := ENNReal.mul_div_cancel hε_ne0 hε_top
  let μ₀ : Measure ((ZMod p × ZMod p) × ZMod q) := (2⁻¹ : ℝ≥0∞) • μ₁ + (2⁻¹ : ℝ≥0∞) • μ₂
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let Q₁ : Measure ((ZMod p × ZMod p) × ZMod q) := w • μ₂ + (1 - w) • μ₀
  let Q₂ : Measure ((ZMod p × ZMod p) × ZMod q) := w • μ₁ + (1 - w) • μ₀
  have hprob_Q₁ : IsProbabilityMeasure Q₁ := ⟨by
    simp only [Q₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, tsub_add_cancel_of_le hw_le]⟩
  have hprob_Q₂ : IsProbabilityMeasure Q₂ := ⟨by
    simp only [Q₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, tsub_add_cancel_of_le hw_le]⟩
  have hsupp_μ₁ : μ₁ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : φ₁ ⁻¹' ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = (D : Set _)ᶜ := by
      ext x; simp [φ₁]
    rw [hpre, uniformOn, cond_apply (Set.toFinite _).measurableSet, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hsupp_μ₂ : μ₂ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : φ₂ ⁻¹' ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = (D : Set _)ᶜ := by
      ext x; simp [φ₂]
    rw [hpre, uniformOn, cond_apply (Set.toFinite _).measurableSet, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hsupp_μ₀ : μ₀ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [μ₀, hsupp_μ₁, hsupp_μ₂]
  have hsupp_Q₁ : Q₁ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [Q₁, hsupp_μ₂, hsupp_μ₀]
  have hsupp_Q₂ : Q₂ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [Q₂, hsupp_μ₁, hsupp_μ₀]
  refine ⟨Q₁, Q₂, hprob_Q₁, hprob_Q₂, hsupp_Q₁, hsupp_Q₂, ?_⟩
  ext A _
  rw [hρ₁, hρ₂]
  simp only [Q₁, Q₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc (1 - ε) * (ρ_agree A + δ₀ * μ₁ A) + ε * (w * μ₂ A + (1 - w) * μ₀ A)
      = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₁ A + (ε * w) * μ₂ A +
          (ε * (1 - w)) * μ₀ A := by ring
    _ = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₁ A + ((1 - ε) * δ₀) * μ₂ A +
          (ε * (1 - w)) * μ₀ A := by rw [hεw]
    _ = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₂ A + (ε * w) * μ₁ A +
          (ε * (1 - w)) * μ₀ A := by rw [hεw]; ring
    _ = (1 - ε) * (ρ_agree A + δ₀ * μ₂ A) + ε * (w * μ₁ A + (1 - w) * μ₀ A) := by ring

/-- **Matching Huber contamination breakdown minimax lower bound (`ε ≥ 4 / p`, via `leCam_two_point_tv`):**
for primes `q < p` with `5 ≤ p`, any `(π_in, π_out)`, any sample size `n`, and `4 / p ≤ ε ≤ 1`,
there exist probability noise laws `Q₁, Q₂` and guarded contaminated dataset laws `S₁, S₂` with
`tvDist S₁ S₂ = 0` such that EVERY estimator `A` suffers worst-case exact-recovery error `≥ 1 / 2`
and worst-case expected 0-1 risk `≥ q / p²`. -/
theorem folded_contaminated_breakdown_leCam_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    {ε : ℝ≥0∞} (hε_lo : ENNReal.ofReal (4 / (p : ℝ)) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
      (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
      Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw p q (Equiv.swap (0 : ZMod p) 1 * π_in) π_out) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 2) ≤
          max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
              (S₂ {d | A d ≠ relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out})) ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget (Equiv.swap (0 : ZMod p) 1 * π_in) π_out)) ∂S₂)) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (0 : ZMod p) 1 * π_in
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hmix_eq⟩ :=
    folded_contaminated_breakdown_exists_indistinguishable hp hq hqp hp5 π_in π_out hε_lo hε_hi
  let S₁ := StatLean.StatisticalLearning.sampleLaw
    ((1 - ε) • foldedIidExampleLaw p q π_in π_out + ε • Q₁) n
  let S₂ := StatLean.StatisticalLearning.sampleLaw
    ((1 - ε) • foldedIidExampleLaw p q π₂ π_out + ε • Q₂) n
  have hG₁ : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out, hQ₁, hε_hi⟩
  have hG₂ : Sampling.GuardedContaminated (foldedIidExampleLaw p q π₂ π_out) Q₂ ε S₂ :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π₂ π_out, hQ₂, hε_hi⟩
  have : IsProbabilityMeasure S₁ := hG₁.isProbabilityMeasure
  have : IsProbabilityMeasure S₂ := hG₂.isProbabilityMeasure
  have hS_eq : S₁ = S₂ := by simp only [S₁, S₂, π₂, hmix_eq]
  have htv0 : Probability.tvDist S₁ S₂ = 0 := by rw [hS_eq, Probability.tvDist_self]
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (1 : ZMod p).val = 1 by
      simpa using (ZMod.val_natCast 1 (n := p)).trans (Nat.mod_eq_of_lt (by omega))] at hv
    omega
  have hne : relabelFoldedTarget π₂ π_out ≠ relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out h01
  refine ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv0, ?_, ?_⟩
  · intro A
    let L₁ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π_in π_out then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π₂ π_out then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f; dsimp only [L₁, L₂]
      by_cases h1 : f = relabelFoldedTarget π_in π_out
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv S₁ S₂ (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ =
        S₁ {d | A d ≠ relabelFoldedTarget π_in π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ =
        S₂ {d | A d ≠ relabelFoldedTarget π₂ π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π₂ π_out} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = relabelFoldedTarget π₂ π_out <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rwa [hint1, hint2] at hlc
  · intro A
    have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out h01
    have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
      hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
    have hlc := leCam_two_point_tv S₁ S₂ (h := A)
      (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
      (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    rwa [hhalf] at hlc

end Regime3Contaminated

/-! ## Section 5: Regime 4 — `Sampling.SelectionBiased` (`Sampling.GuardedSelectionBiased`) -/

section Regime4SelectionBiased

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- **Single-hypothesis survival bound under bounded-below selection bias:**
under `Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S`, if
`sel (x, f* x) / Z ≥ c` for all `x` (`0 < c ≤ 1`), then
`S {d | ∀ i, h (d i).1 = (d i).2} ≤ exp (-n * c * foldedDisagreeFrac h f*)`. -/
theorem folded_selectionBiased_zero_empErr_le_exp
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlow : ∀ x : ZMod p × ZMod p,
      ENNReal.ofReal c ≤
        sel (x, relabelFoldedTarget π_in π_out x) /
          ∫⁻ z, sel z ∂foldedIidExampleLaw p q π_in π_out)
    (h : ZMod p × ZMod p → ZMod q) :
    S {d | ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal
        (Real.exp (-(n : ℝ) * c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))) := by
  let ρ := foldedIidExampleLaw p q π_in π_out
  let Z : ℝ≥0∞ := ∫⁻ z, sel z ∂ρ
  let ρ_sel : Measure ((ZMod p × ZMod p) × ZMod q) := Z⁻¹ • ρ.withDensity sel
  have : IsProbabilityMeasure ρ_sel := hG.isProbabilityMeasure_reweighted
  have hE_ge : ENNReal.ofReal (c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) ≤
      ρ_sel {z | h z.1 ≠ z.2} := by
    have hE_meas : MeasurableSet {z : (ZMod p × ZMod p) × ZMod q | h z.1 ≠ z.2} :=
      (Set.toFinite _).measurableSet
    have h1 : ρ_sel {z | h z.1 ≠ z.2} = ∫⁻ z in {z | h z.1 ≠ z.2}, (sel z / Z) ∂ρ := by
      simp only [ρ_sel, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hE_meas]
      rw [← lintegral_const_mul _ (measurable_of_countable _)]
      refine setLIntegral_congr_fun hE_meas fun z _ => ?_
      rw [div_eq_mul_inv, mul_comm]
    rw [h1]
    have hmap : ∫⁻ z in {z | h z.1 ≠ z.2}, (sel z / Z) ∂ρ =
        ∫⁻ x in {x : ZMod p × ZMod p | h x ≠ relabelFoldedTarget π_in π_out x},
          (sel (x, relabelFoldedTarget π_in π_out x) / Z)
          ∂uniformOn (Set.univ : Set (ZMod p × ZMod p)) := by
      have hpre : (fun x : ZMod p × ZMod p => (x, relabelFoldedTarget π_in π_out x)) ⁻¹'
          {z | h z.1 ≠ z.2} = {x : ZMod p × ZMod p | h x ≠ relabelFoldedTarget π_in π_out x} := by
        ext x; simp
      dsimp only [ρ]
      rw [foldedIidExampleLaw_eq_map,
        setLIntegral_map hE_meas (measurable_of_countable _) (measurable_of_countable _), hpre]
    rw [hmap]
    calc ENNReal.ofReal (c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
        = ENNReal.ofReal c * ENNReal.ofReal (foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) :=
          ENNReal.ofReal_mul hc0.le
      _ = ENNReal.ofReal c *
            uniformOn (Set.univ : Set (ZMod p × ZMod p))
              {x | h x ≠ relabelFoldedTarget π_in π_out x} := by
          rw [foldedDisagreeFrac_eq_disagreeFrac, ← taskDist_uniformOn_eq_disagreeFrac, taskDist]
      _ = ∫⁻ _x in {x : ZMod p × ZMod p | h x ≠ relabelFoldedTarget π_in π_out x},
            ENNReal.ofReal c ∂uniformOn (Set.univ : Set (ZMod p × ZMod p)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in {x : ZMod p × ZMod p | h x ≠ relabelFoldedTarget π_in π_out x},
            (sel (x, relabelFoldedTarget π_in π_out x) / Z)
            ∂uniformOn (Set.univ : Set (ZMod p × ZMod p)) :=
          setLIntegral_mono (measurable_of_countable _) fun x _ => hlow x
  have hagree_le : ρ_sel {z | h z.1 = z.2} ≤
      ENNReal.ofReal (1 - c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) := by
    have hcompl : {z : (ZMod p × ZMod p) × ZMod q | h z.1 = z.2} =
        {z : (ZMod p × ZMod p) × ZMod q | h z.1 ≠ z.2}ᶜ := by ext z; simp
    rw [hcompl, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ]
    have hsub := tsub_le_tsub_left hE_ge (1 : ℝ≥0∞)
    have hof : (1 : ℝ≥0∞) - ENNReal.ofReal (c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) =
        ENNReal.ofReal (1 - c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) := by
      rw [← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (mul_nonneg hc0.le (foldedDisagreeFrac_nonneg _ _))]
    exact hof ▸ hsub
  have hpi : {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} =
      Set.univ.pi (fun _ : Fin n => {z : (ZMod p × ZMod p) × ZMod q | h z.1 = z.2}) := by
    ext d; simp
  have hS_eq : S = StatLean.StatisticalLearning.sampleLaw ρ_sel n := hG.selectionBiased
  rw [hS_eq]
  unfold StatLean.StatisticalLearning.sampleLaw
  rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcd_le1 : c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ≤ 1 := by
    calc c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)
        ≤ 1 * 1 := mul_le_mul hc1 (foldedDisagreeFrac_le_one _ _)
            (foldedDisagreeFrac_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  calc (ρ_sel {z | h z.1 = z.2}) ^ n
      ≤ (ENNReal.ofReal (1 - c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))) ^ n :=
        pow_le_pow_left' hagree_le n
    _ = ENNReal.ofReal ((1 - c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) ^ n) :=
        (ENNReal.ofReal_pow (sub_nonneg.mpr hcd_le1) n).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * (c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)))) :=
        ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp hcd_le1 n)
    _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * c * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))) := by
        ring_nf

/-- **Effective-sample-size uniform generalization bound under selection bias:**
`Pr_{S_sel}[∃ h ∈ foldedHypothesisClass p q, empErr = 0 ∧ foldedDisagreeFrac h f* > ε]`
`≤ ((p! * q!) / 2) * exp (-n * c * ε)`. -/
theorem folded_selectionBiased_uniform_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlow : ∀ x : ZMod p × ZMod p,
      ENNReal.ofReal c ≤
        sel (x, relabelFoldedTarget π_in π_out x) /
          ∫⁻ z, sel z ∂foldedIidExampleLaw p q π_in π_out)
    (ε : ℝ) :
    S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
        ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * c * ε)) := by
  let H : Finset (ZMod p × ZMod p → ZMod q) := foldedHypothesisFinset p q
  let Hbad : Finset (ZMod p × ZMod p → ZMod q) :=
    H.filter (fun h => ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
            ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ⊆
        ⋃ h ∈ Hbad, {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hfit, hbad⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(mem_foldedHypothesisFinset h).mpr hhH, hbad⟩) hfit
  calc S {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
            ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)}
      ≤ S (⋃ h ∈ Hbad, {d | ∀ i, h (d i).1 = (d i).2}) := measure_mono hsub
    _ ≤ ∑ h ∈ Hbad, S {d | ∀ i, h (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hbad, ENNReal.ofReal (Real.exp (-(n : ℝ) * c * ε)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hbad : ε < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) :=
          (Finset.mem_filter.mp hh).2
        refine (folded_selectionBiased_zero_empErr_le_exp π_in π_out hG hc0 hc1 hlow h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hnc : 0 ≤ (n : ℝ) * c := by positivity
        nlinarith
    _ = (Hbad.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * c * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * c * ε)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * c * ε)) := by
        rw [card_foldedHypothesisFinset_prime hp hq hqp,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Effective-sample-size (`1 / c`) exact recovery upper bound under selection bias:**
for primes `q < p`, any minimum nonzero separation `Δ > 0`, `0 < c ≤ 1`, and
`n ≥ (1 / (c * Δ)) * log (((p! * q!) / 2) / δ)`, the probability that ANY incorrect hypothesis
fits the selection-biased sample is at most `δ`. Reduces identically to the IID bound at `c = 1`. -/
theorem folded_selectionBiased_recovery_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hlow : ∀ x : ZMod p × ZMod p,
      ENNReal.ofReal c ≤
        sel (x, relabelFoldedTarget π_in π_out x) /
          ∫⁻ z, sel z ∂foldedIidExampleLaw p q π_in π_out)
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hsep : ∀ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out →
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out))
    (hsample : (1 / (c * Δ)) *
        Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ)) :
    S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
        ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq.two_le
    have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
    exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
  let H : Finset (ZMod p × ZMod p → ZMod q) := foldedHypothesisFinset p q
  let Hwrong : Finset (ZMod p × ZMod p → ZMod q) :=
    H.filter (fun h => h ≠ relabelFoldedTarget π_in π_out)
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2} ⊆
        ⋃ h ∈ Hwrong, {d : Fin n → (ZMod p × ZMod p) × ZMod q | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hne, hfit⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(mem_foldedHypothesisFinset h).mpr hhH, hne⟩) hfit
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hcΔ_pos : 0 < c * Δ := mul_pos hc0 hΔ
  have hlog : Real.log (M / δ) ≤ (n : ℝ) * c * Δ := by
    have hmul := mul_le_mul_of_nonneg_right hsample hcΔ_pos.le
    have hcancel : (1 / (c * Δ)) * Real.log (M / δ) * (c * Δ) = Real.log (M / δ) := by
      field_simp [hcΔ_pos.ne']
    linarith
  have hexp_le : M * Real.exp (-(n : ℝ) * c * Δ) ≤ δ := by
    calc M * Real.exp (-(n : ℝ) * c * Δ)
        ≤ M * Real.exp (-Real.log (M / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
      _ = M * (Real.exp (Real.log (M / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = M * (M / δ)⁻¹ := by rw [Real.exp_log (div_pos hM_pos hδ)]
      _ = δ := by field_simp [hM_pos.ne', hδ.ne']
  calc S {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
            ∀ i, h (d i).1 = (d i).2}
      ≤ S (⋃ h ∈ Hwrong, {d | ∀ i, h (d i).1 = (d i).2}) := measure_mono hsub
    _ ≤ ∑ h ∈ Hwrong, S {d | ∀ i, h (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * c * Δ)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hmem := Finset.mem_filter.mp hh
        have hΔh := hsep h ((mem_foldedHypothesisFinset h).mp hmem.1) hmem.2
        refine (folded_selectionBiased_zero_empErr_le_exp π_in π_out hG hc0 hc1 hlow h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hnc : 0 ≤ (n : ℝ) * c := by positivity
        nlinarith
    _ = (Hwrong.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * c * Δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * c * Δ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal (M * Real.exp (-(n : ℝ) * c * Δ)) := by
        rw [card_foldedHypothesisFinset_prime hp hq hqp,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hexp_le

/-- **Blind-spot indistinguishability under selection bias for Task 2:** if `sel` vanishes on
all input pairs touching `u` or `v`, then `relabelFoldedTarget π_in π_out` and
`relabelFoldedTarget (Equiv.swap u v * π_in) π_out` induce identical selection-biased dataset laws
(`tvDist S₁ S₂ = 0`). -/
theorem folded_selectionBiased_blindSpot_eq
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {u v : ZMod p} {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hblind : ∀ x ∈ inputTouchSet u ∪ inputTouchSet v,
      sel (x, relabelFoldedTarget π_in π_out x) = 0 ∧
      sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0)
    (hG₁ : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S₁)
    (hS₂ : Sampling.SelectionBiased
      (foldedIidExampleLaw p q (Equiv.swap u v * π_in) π_out) sel S₂) :
    Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q (Equiv.swap u v * π_in) π_out) sel S₂ ∧
      S₁ = S₂ ∧ Probability.tvDist S₁ S₂ = 0 := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap u v * π_in
  have hwd_eq : (foldedIidExampleLaw p q π_in π_out).withDensity sel =
      (foldedIidExampleLaw p q π₂ π_out).withDensity sel := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      foldedIidExampleLaw_eq_map, foldedIidExampleLaw_eq_map,
      setLIntegral_map hA (measurable_of_countable _) (measurable_of_countable _),
      setLIntegral_map hA (measurable_of_countable _) (measurable_of_countable _)]
    rw [← lintegral_indicator (measurable_of_countable _ hA),
      ← lintegral_indicator (measurable_of_countable _ hA)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ inputTouchSet u ∪ inputTouchSet v
    · have h0 := hblind x hx
      simp only [Set.indicator_apply, Set.mem_preimage]
      split_ifs <;> simp [π₂, h0.1, h0.2]
    · rw [Finset.mem_union, not_or] at hx
      have hagree : relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x :=
        inputSwap_agrees_outside_touchSet π_in π_out hx.1 hx.2
      simp only [Set.indicator_apply, Set.mem_preimage, hagree]
  have hZ_eq : ∫⁻ z, sel z ∂foldedIidExampleLaw p q π_in π_out =
      ∫⁻ z, sel z ∂foldedIidExampleLaw p q π₂ π_out := by
    have h := congrArg (fun μ : Measure ((ZMod p × ZMod p) × ZMod q) => μ Set.univ) hwd_eq
    simpa [withDensity_apply _ MeasurableSet.univ] using h
  have hG₂ : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π₂ π_out) sel S₂ :=
    ⟨hS₂, hZ_eq ▸ hG₁.integral_ne_zero, hZ_eq ▸ hG₁.integral_ne_top⟩
  have hS_eq : S₁ = S₂ := by rw [hG₁.selectionBiased, hS₂, hZ_eq, hwd_eq]
  exact ⟨hG₂, hS_eq, by rw [hS_eq, Probability.tvDist_self]⟩

/-- **Matching blind-spot vanishing-weight minimax lower bound under selection bias (via
`leCam_two_point_tv`):** for primes `q < p` with `5 ≤ p` and distinct `u ≠ v`, if `sel` puts zero
weight on `inputTouchSet u ∪ inputTouchSet v`, then `tvDist S₁ S₂ = 0` and EVERY estimator `A`
suffers worst-case exact-recovery error `≥ 1 / 2` and worst-case expected 0-1 risk `≥ q / p²`. -/
theorem folded_selectionBiased_blindSpot_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {u v : ZMod p} (huv : u ≠ v) {sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞}
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hblind : ∀ x ∈ inputTouchSet u ∪ inputTouchSet v,
      sel (x, relabelFoldedTarget π_in π_out x) = 0 ∧
      sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0)
    (hG₁ : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel S₁)
    (hS₂ : Sampling.SelectionBiased
      (foldedIidExampleLaw p q (Equiv.swap u v * π_in) π_out) sel S₂)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 2) ≤
      max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
          (S₂ {d | A d ≠ relabelFoldedTarget (Equiv.swap u v * π_in) π_out}) ∧
    ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
            (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)) ∂S₂) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap u v * π_in
  obtain ⟨hG₂, _, htv0⟩ := folded_selectionBiased_blindSpot_eq π_in π_out hblind hG₁ hS₂
  have : IsProbabilityMeasure S₁ := hG₁.isProbabilityMeasure
  have : IsProbabilityMeasure S₂ := hG₂.isProbabilityMeasure
  have hne : relabelFoldedTarget π₂ π_out ≠ relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv
  constructor
  · let L₁ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π_in π_out then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π₂ π_out then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f; dsimp only [L₁, L₂]
      by_cases h1 : f = relabelFoldedTarget π_in π_out
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv S₁ S₂ (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ =
        S₁ {d | A d ≠ relabelFoldedTarget π_in π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ =
        S₂ {d | A d ≠ relabelFoldedTarget π₂ π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π₂ π_out} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = relabelFoldedTarget π₂ π_out <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rwa [hint1, hint2] at hlc
  · have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
    have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
      hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
    have hlc := leCam_two_point_tv S₁ S₂ (h := A)
      (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
      (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    rwa [hhalf] at hlc

end Regime4SelectionBiased

/-! ## Section 6: Algorithm-Independent Minimax 0-1 Risk Lifts -/

section MinimaxLift

variable {p q : ℕ} [NeZero p] [NeZero q]

/-! ### 6A: Two-point transposition TV couplings and `leCam_two_point_tv` minimax risk lifts -/

/-- **Two-point input-transposition TV upper bound under `Sampling.IID`:**
for `p ≥ 4`, `tvDist (foldedIidDatasetLaw p q π_in π_out n) (foldedIidDatasetLaw p q (swap u v * π_in) π_out n) ≤ 1 - (1 - 4 / p) ^ n`. -/
theorem tvDist_folded_iid_swap_le (hp : 4 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (u v : ZMod p) (n : ℕ) :
    Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
        (foldedIidDatasetLaw p q (Equiv.swap u v * π_in) π_out n) ≤
      1 - ENNReal.ofReal ((1 - 4 / (p : ℝ)) ^ n) := by
  let π₂ := Equiv.swap u v * π_in
  rw [foldedIidDatasetLaw_eq_map π_in π_out n, foldedIidDatasetLaw_eq_map π₂ π_out n]
  have htv := tvDist_deterministic_map_le
    (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (f₁ := relabelFoldedTarget π_in π_out) (f₂ := relabelFoldedTarget π₂ π_out)
    (measurable_of_countable _) (measurable_of_countable _) (Set.toFinite _).measurableSet
  refine htv.trans (tsub_le_tsub_left ?_ 1)
  have hG_eq :
      (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p)))
          {x | ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        ENNReal.ofReal
          ((1 - foldedDisagreeFrac (relabelFoldedTarget π₂ π_out)
            (relabelFoldedTarget π_in π_out)) ^ n) := by
    have hpi : {x : Fin n → ZMod p × ZMod p |
          ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        Set.univ.pi (fun _ : Fin n =>
          {x : ZMod p × ZMod p |
            relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x}) := by
      ext x; simp [eq_comm]
    rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : uniformOn (Set.univ : Set (ZMod p × ZMod p))
          {x | relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x} =
        ENNReal.ofReal (1 - foldedDisagreeFrac (relabelFoldedTarget π₂ π_out)
          (relabelFoldedTarget π_in π_out)) := by
      have hc : {x : ZMod p × ZMod p |
            relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x} =
          {x : ZMod p × ZMod p |
            relabelFoldedTarget π₂ π_out x ≠ relabelFoldedTarget π_in π_out x}ᶜ := by ext x; simp
      rw [hc, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
        ← taskDist, taskDist_uniformOn_eq_disagreeFrac, ← foldedDisagreeFrac_eq_disagreeFrac,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (foldedDisagreeFrac_nonneg _ _)]
    rw [h1, ENNReal.ofReal_pow (sub_nonneg.mpr (foldedDisagreeFrac_le_one _ _))]
  rw [hG_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4p : 4 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp
  have hdis := foldedDisagreeFrac_inputSwap_le π_in π_out u v
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) n)

/-- **Two-point `leCam_two_point_tv` minimax expected 0-1 risk lower bound under `Sampling.IID`:**
for primes `q < p` with `5 ≤ p`, `u ≠ v`, and EVERY estimator `A`,
`(q / p²) * (1 - 4 / p) ^ n ≤ max (E_{S₁}[risk f₁]) (E_{S₂}[risk f₂])`. -/
theorem folded_iid_twoPoint_minimax_risk_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} (huv : u ≠ v) (n : ℕ)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 - 4 / (p : ℝ)) ^ n) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
            ∂foldedIidDatasetLaw p q π_in π_out n)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget (Equiv.swap u v * π_in) π_out))
            ∂foldedIidDatasetLaw p q (Equiv.swap u v * π_in) π_out n) := by
  let π₂ := Equiv.swap u v * π_in
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h4p : 4 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast (by omega : 4 ≤ p)
  have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
    rw [foldedDisagreeFrac_symm]; exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
  have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
        foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
    hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
  have hlc := leCam_two_point_tv
    (foldedIidDatasetLaw p q π_in π_out n) (foldedIidDatasetLaw p q π₂ π_out n) (h := A)
    (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
    (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
    (measurable_of_countable _) (measurable_of_countable _) hsep
  have h1tv : ENNReal.ofReal ((1 - 4 / (p : ℝ)) ^ n) ≤
      1 - Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
        (foldedIidDatasetLaw p q π₂ π_out n) := by
    have h := tvDist_folded_iid_swap_le (by omega) π_in π_out u v n
    have h4p_nn : (0 : ℝ) ≤ 4 / (p : ℝ) := by positivity
    have hle1 : ENNReal.ofReal ((1 - 4 / (p : ℝ)) ^ n) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by linarith) (by linarith))
    have hsub := tsub_le_tsub_left h (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) - (1 - ENNReal.ofReal ((1 - 4 / (p : ℝ)) ^ n)) =
        ENNReal.ofReal ((1 - 4 / (p : ℝ)) ^ n) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1
    rwa [hid] at hsub
  have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
  calc ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 - 4 / (p : ℝ)) ^ n)
      = ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          ENNReal.ofReal ((1 - 4 / (p : ℝ)) ^ n) := by
        rw [hhalf, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          (1 - Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
            (foldedIidDatasetLaw p q π₂ π_out n)) := by gcongr
    _ ≤ max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
              ∂foldedIidDatasetLaw p q π_in π_out n)
            (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π₂ π_out))
              ∂foldedIidDatasetLaw p q π₂ π_out n) := hlc

/-- **Two-point input-transposition TV upper bound under `Sampling.WithoutReplacement`:**
for `n ≤ p²`, `tvDist S₁ S₂ ≤ 1 - ((p² - 4 * p).descFactorial n) / ((p²).descFactorial n)`. -/
theorem tvDist_folded_withoutReplacement_swap_le
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (u v : ZMod p) {n : ℕ} (hn : n ≤ p * p)
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS₁ : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁)
    (hS₂ : Sampling.WithoutReplacement (relabelFoldedTask (Equiv.swap u v * π_in) π_out) S₂) :
    Probability.tvDist S₁ S₂ ≤
      1 - ENNReal.ofReal
        (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
  let π₂ := Equiv.swap u v * π_in
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  have : IsProbabilityMeasure (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn_injective hnX
  rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out) hS₁,
    withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π₂ π_out) hS₂]
  have htv := tvDist_deterministic_map_le
    (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x})
    (f₁ := relabelFoldedTarget π_in π_out) (f₂ := relabelFoldedTarget π₂ π_out)
    (measurable_of_countable _) (measurable_of_countable _) (Set.toFinite _).measurableSet
  refine htv.trans (tsub_le_tsub_left ?_ 1)
  have hG_eq :
      uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}
          {x | ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        ENNReal.ofReal
          (((p * p - foldedDisagreeCount (relabelFoldedTarget π₂ π_out)
            (relabelFoldedTarget π_in π_out)).descFactorial n : ℝ) /
            ((p * p).descFactorial n : ℝ)) := by
    have hset : {x : Fin n → ZMod p × ZMod p |
          ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        {x | ∀ i, x i ∉ disagreeSet (relabelFoldedTarget π₂ π_out)
          (relabelFoldedTarget π_in π_out)} := by
      ext x; simp [disagreeSet, eq_comm]
    rw [hset, uniformOn_injective_avoid_eq hnX, hXcard]; rfl
  rw [hG_eq]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hdis_le := foldedDisagreeCount_inputSwap_le π_in π_out u v
  exact_mod_cast Nat.descFactorial_le n (Nat.sub_le_sub_left hdis_le (p * p))

/-- **Two-point `leCam_two_point_tv` minimax expected 0-1 risk lower bound under
`Sampling.WithoutReplacement`:** for primes `q < p` with `5 ≤ p`, `u ≠ v`, `n ≤ p²`, and EVERY
estimator `A`,
`(q / p²) * ((p² - 4 * p).descFactorial n / (p²).descFactorial n) ≤ max (E_{S₁}[risk f₁]) (E_{S₂}[risk f₂])`. -/
theorem folded_withoutReplacement_twoPoint_minimax_risk_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {u v : ZMod p} (huv : u ≠ v) {n : ℕ} (hn : n ≤ p * p)
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS₁ : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁)
    (hS₂ : Sampling.WithoutReplacement (relabelFoldedTask (Equiv.swap u v * π_in) π_out) S₂)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
        (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
            (relabelFoldedTarget (Equiv.swap u v * π_in) π_out)) ∂S₂) := by
  let π₂ := Equiv.swap u v * π_in
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  have : IsProbabilityMeasure S₁ := isProbabilityMeasure_withoutReplacement_of_le hnX hS₁
  have : IsProbabilityMeasure S₂ := isProbabilityMeasure_withoutReplacement_of_le hnX hS₂
  have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
    rw [foldedDisagreeFrac_symm]; exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
  have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
        foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
    hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
  have hlc := leCam_two_point_tv S₁ S₂ (h := A)
    (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
    (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
    (measurable_of_countable _) (measurable_of_countable _) hsep
  have hratio_le1 : ((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ) ≤ 1 := by
    have hden_pos : (0 : ℝ) < ((p * p).descFactorial n : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
    rw [div_le_one hden_pos]
    exact_mod_cast Nat.descFactorial_le n (Nat.sub_le _ _)
  have h1tv :
      ENNReal.ofReal (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ≤
        1 - Probability.tvDist S₁ S₂ := by
    have h := tvDist_folded_withoutReplacement_swap_le π_in π_out u v hn hS₁ hS₂
    have hle1 :
        ENNReal.ofReal (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hratio_le1
    have hsub := tsub_le_tsub_left h (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) -
        (1 - ENNReal.ofReal (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) =
        ENNReal.ofReal (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1
    rwa [hid] at hsub
  have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
  calc ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
          (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)))
      = ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          ENNReal.ofReal (((p * p - 4 * p).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
        rw [hhalf, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
          (1 - Probability.tvDist S₁ S₂) := by gcongr
    _ ≤ max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
            (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π₂ π_out)) ∂S₂) := hlc

/-! ### 6B: Full `Ω(p log p)` algorithm-independent minimax lower bounds (WithoutReplacement & IID) -/

/-- **General absent-input-token involution symmetrization lower bound for Task 2:**
if a permutation-indexed family `S π_in` is invariant at every dataset `d` under swapping any two
absent input tokens `u, v ∈ absentInputTokens d`, leaves `≥ 2` input tokens absent with probability
`≥ c`, and `L` separates every input transposition neighbor by `≥ Δ`, then for EVERY estimator `A`,
`ENNReal.ofReal (Δ / 2) * c ≤ ⨆ π_in, ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂(S π_in)`. -/
theorem folded_minimax_lower_bound_of_absent_tokens {n : ℕ}
    (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod q))
    (hinv : ∀ (π_in : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod q)
      {u v : ZMod p}, u ∈ absentInputTokens d → v ∈ absentInputTokens d →
      S (Equiv.swap u v * π_in) {d} = S π_in {d})
    {c : ENNReal}
    (hprob : ∀ π_in : Equiv.Perm (ZMod p), c ≤ S π_in {d | 2 ≤ (absentInputTokens d).card})
    {L : (ZMod p × ZMod p → ZMod q) → Equiv.Perm (ZMod p) → ℝ}
    {Δ : ℝ}
    (hsep : ∀ (f : ZMod p × ZMod p → ZMod q) (π_in : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → Δ ≤ L f π_in + L f (Equiv.swap u v * π_in))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (Δ / 2) * c ≤
      ⨆ π_in : Equiv.Perm (ZMod p), ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂(S π_in) := by
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]; exact zero_le
  set M : ℝ≥0∞ := ⨆ π_in : Equiv.Perm (ZMod p), ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂(S π_in)
  let Dgood : Finset (Fin n → (ZMod p × ZMod p) × ZMod q) :=
    Finset.univ.filter (fun d => 2 ≤ (absentInputTokens d).card)
  have hlint_eq : ∀ π_in : Equiv.Perm (ZMod p),
      ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂(S π_in) =
        ∑ d : Fin n → (ZMod p × ZMod p) × ZMod q, ENNReal.ofReal (L (A d) π_in) * S π_in {d} :=
    fun π_in => lintegral_fintype _
  have hmeas_Dgood : ∀ π_in : Equiv.Perm (ZMod p),
      S π_in {d | 2 ≤ (absentInputTokens d).card} = ∑ d ∈ Dgood, S π_in {d} := by
    intro π_in
    have hset : {d : Fin n → (ZMod p × ZMod p) × ZMod q | 2 ≤ (absentInputTokens d).card} =
        ⋃ d ∈ Dgood, ({d} : Set _) := by ext d; simp [Dgood]
    rw [hset, measure_biUnion_finset]
    · intro d₁ _ d₂ _ hne; exact Set.disjoint_singleton.mpr hne
    · intro d _; exact measurableSet_singleton d
  have hpair_d : ∀ d ∈ Dgood,
      ENNReal.ofReal Δ * ∑ π_in : Equiv.Perm (ZMod p), S π_in {d} ≤
        2 * ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d} := by
    intro d hd
    have h2 := (Finset.mem_filter.mp hd).2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (absentInputTokens d).card)
    let σ : Equiv.Perm (ZMod p) := Equiv.swap u v
    have hbij : ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) (σ * π_in)) * S (σ * π_in) {d} =
        ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d} :=
      Equiv.sum_comp (Equiv.mulLeft σ) (fun π_in => ENNReal.ofReal (L (A d) π_in) * S π_in {d})
    calc ENNReal.ofReal Δ * ∑ π_in : Equiv.Perm (ZMod p), S π_in {d}
        = ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal Δ * S π_in {d} := Finset.mul_sum _ _ _
      _ ≤ ∑ π_in : Equiv.Perm (ZMod p),
            (ENNReal.ofReal (L (A d) π_in) + ENNReal.ofReal (L (A d) (σ * π_in))) * S π_in {d} := by
          refine Finset.sum_le_sum fun π_in _ => mul_le_mul_of_nonneg_right ?_ zero_le
          exact (ENNReal.ofReal_le_ofReal (hsep (A d) π_in huv)).trans ENNReal.ofReal_add_le
      _ = ∑ π_in : Equiv.Perm (ZMod p),
            (ENNReal.ofReal (L (A d) π_in) * S π_in {d} +
              ENNReal.ofReal (L (A d) (σ * π_in)) * S (σ * π_in) {d}) := by
          refine Finset.sum_congr rfl fun π_in _ => by rw [add_mul, hinv π_in d hu hv]
      _ = (∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d}) +
            (∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) (σ * π_in)) * S (σ * π_in) {d}) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d} := by
          rw [hbij, two_mul]
  let Nperm : ℕ := Fintype.card (Equiv.Perm (ZMod p))
  have hNperm_pos : 0 < Nperm := Fintype.card_pos_iff.mpr ⟨1⟩
  have hNperm_ne0 : (Nperm : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNperm_pos)
  have hNperm_top : (Nperm : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Nperm
  have hkey : (2 * (Nperm : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * c) ≤ (2 * (Nperm : ℝ≥0∞)) * M := by
    have h2Δ : 2 * ENNReal.ofReal (Δ / 2) = ENNReal.ofReal Δ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    calc (2 * (Nperm : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * c)
        = ENNReal.ofReal Δ * ((Nperm : ℝ≥0∞) * c) := by
          rw [show (2 * (Nperm : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * c) =
            (2 * ENNReal.ofReal (Δ / 2)) * ((Nperm : ℝ≥0∞) * c) by ring, h2Δ]
      _ = ENNReal.ofReal Δ * ∑ _π_in : Equiv.Perm (ZMod p), c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal Δ * ∑ π_in : Equiv.Perm (ZMod p),
            S π_in {d | 2 ≤ (absentInputTokens d).card} :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π_in _ => hprob π_in) zero_le
      _ = ENNReal.ofReal Δ * ∑ π_in : Equiv.Perm (ZMod p), ∑ d ∈ Dgood, S π_in {d} := by
          simp_rw [hmeas_Dgood]
      _ = ∑ d ∈ Dgood, ENNReal.ofReal Δ * ∑ π_in : Equiv.Perm (ZMod p), S π_in {d} := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ d ∈ Dgood, 2 * ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d} :=
          Finset.sum_le_sum hpair_d
      _ = 2 * ∑ d ∈ Dgood, ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d} :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ d : Fin n → (ZMod p × ZMod p) × ZMod q,
            ∑ π_in : Equiv.Perm (ZMod p), ENNReal.ofReal (L (A d) π_in) * S π_in {d} :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset (Finset.subset_univ Dgood)) zero_le
      _ = 2 * ∑ π_in : Equiv.Perm (ZMod p), ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂(S π_in) := by
          rw [Finset.sum_comm]; simp_rw [hlint_eq]
      _ ≤ 2 * ∑ _π_in : Equiv.Perm (ZMod p), M :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun π_in _ =>
              le_iSup (fun π => ∫⁻ d, ENNReal.ofReal (L (A d) π) ∂(S π)) π_in) zero_le
      _ = (2 * (Nperm : ℝ≥0∞)) * M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero two_ne_zero hNperm_ne0)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNperm_top)).mp hkey

/-- Singleton invariance of any folded pushforward dataset law under swapping two absent input tokens. -/
private theorem folded_map_singleton_swap_invariant {n : ℕ}
    (P_X : Measure (Fin n → ZMod p × ZMod p))
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (d : Fin n → (ZMod p × ZMod p) × ZMod q)
    {u v : ZMod p} (hu : u ∈ absentInputTokens d) (hv : v ∈ absentInputTokens d) :
    P_X.map (fun x i => (x i, relabelFoldedTarget (Equiv.swap u v * π_in) π_out (x i))) {d} =
      P_X.map (fun x i => (x i, relabelFoldedTarget π_in π_out (x i))) {d} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  rw [absentInputTokens, Finset.mem_filter] at hu hv
  constructor
  · intro h i
    have hxi : x i = (d i).1 := congrArg Prod.fst (h i)
    have hyi : relabelFoldedTarget (Equiv.swap u v * π_in) π_out (x i) = (d i).2 :=
      congrArg Prod.snd (h i)
    have hu_not : x i ∉ inputTouchSet u := by
      have hu' := hu.2 i; rw [hxi]; simp [inputTouchSet, hu'.1, hu'.2]
    have hv_not : x i ∉ inputTouchSet v := by
      have hv' := hv.2 i; rw [hxi]; simp [inputTouchSet, hv'.1, hv'.2]
    have hsw := inputSwap_agrees_outside_touchSet π_in π_out hu_not hv_not
    exact Prod.ext hxi (hsw.symm.trans hyi)
  · intro h i
    have hxi : x i = (d i).1 := congrArg Prod.fst (h i)
    have hyi : relabelFoldedTarget π_in π_out (x i) = (d i).2 := congrArg Prod.snd (h i)
    have hu_not : x i ∉ inputTouchSet u := by
      have hu' := hu.2 i; rw [hxi]; simp [inputTouchSet, hu'.1, hu'.2]
    have hv_not : x i ∉ inputTouchSet v := by
      have hv' := hv.2 i; rw [hxi]; simp [inputTouchSet, hv'.1, hv'.2]
    have hsw := inputSwap_agrees_outside_touchSet π_in π_out hu_not hv_not
    exact Prod.ext hxi (hsw.trans hyi)

/-- **Algorithm-independent `Ω(p log p)` minimax exact-recovery lower bound under `Sampling.IID`:**
for primes `q < p` with `17 ≤ p`, `n ≤ (p / 8) * log p`, and fixed `π_out`, EVERY estimator `A`
suffers worst-case exact-recovery error probability at least `1 / 4` across `π_in`. -/
theorem folded_iid_minimax_exact_recovery_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π_in : Equiv.Perm (ZMod p),
        foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out} := by
  let L : (ZMod p × ZMod p → ZMod q) → Equiv.Perm (ZMod p) → ℝ :=
    fun f π_in => if f = relabelFoldedTarget π_in π_out then 0 else 1
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod q) (π_in : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → (1 : ℝ) ≤ L f π_in + L f (Equiv.swap u v * π_in) := by
    intro f π_in u v huv
    dsimp only [L]
    have hne := inputSwap_relabelFoldedTarget_ne hp hq hqp (by omega) π_in π_out huv
    by_cases h1 : f = relabelFoldedTarget π_in π_out
    · simp [h1, hne.symm]
    · split_ifs <;> norm_num
  have hinv : ∀ (π_in : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod q)
      {u v : ZMod p}, u ∈ absentInputTokens d → v ∈ absentInputTokens d →
      foldedIidDatasetLaw p q (Equiv.swap u v * π_in) π_out n {d} =
        foldedIidDatasetLaw p q π_in π_out n {d} := by
    intro π_in d u v hu hv
    rw [foldedIidDatasetLaw_eq_map, foldedIidDatasetLaw_eq_map]
    exact folded_map_singleton_swap_invariant _ π_in π_out d hu hv
  have hbound := folded_minimax_lower_bound_of_absent_tokens
    (fun π_in => foldedIidDatasetLaw p q π_in π_out n) hinv
    (fun π_in => folded_iid_absent_tokens_ge_two_prob hp17 π_in π_out hn_small) hsep A
  have hlhs : ENNReal.ofReal (1 / 4 : ℝ) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [hlhs]
  refine hbound.trans_eq (iSup_congr fun π_in => ?_)
  have hind : (fun d => ENNReal.ofReal (L (A d) π_in)) =
      ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
    funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L, h1]
  rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]

/-- **Algorithm-independent `Ω(p log p)` minimax expected 0-1 risk lower bound under `Sampling.IID`:**
for primes `q < p` with `17 ≤ p`, `n ≤ (p / 8) * log p`, and fixed `π_out`, EVERY estimator `A`
suffers worst-case expected population 0-1 risk at least `q / (2 * p²)`. -/
theorem folded_iid_minimax_risk_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal ((q : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
      ⨆ π_in : Equiv.Perm (ZMod p),
        ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
          ∂foldedIidDatasetLaw p q π_in π_out n := by
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod q) (π_in : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget (Equiv.swap u v * π_in) π_out) := by
    intro f π_in u v huv
    have hge : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out)
          (relabelFoldedTarget (Equiv.swap u v * π_in) π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp (by omega) π_in π_out huv
    exact hge.trans (foldedDisagreeFrac_triangle _ _ f)
  have hinv : ∀ (π_in : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod q)
      {u v : ZMod p}, u ∈ absentInputTokens d → v ∈ absentInputTokens d →
      foldedIidDatasetLaw p q (Equiv.swap u v * π_in) π_out n {d} =
        foldedIidDatasetLaw p q π_in π_out n {d} := by
    intro π_in d u v hu hv
    rw [foldedIidDatasetLaw_eq_map, foldedIidDatasetLaw_eq_map]
    exact folded_map_singleton_swap_invariant _ π_in π_out d hu hv
  have hbound := folded_minimax_lower_bound_of_absent_tokens
    (fun π_in => foldedIidDatasetLaw p q π_in π_out n) hinv
    (fun π_in => folded_iid_absent_tokens_ge_two_prob hp17 π_in π_out hn_small) hsep A
  have hlhs : ENNReal.ofReal ((q : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) =
      ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [hlhs]; exact hbound

/-- **Algorithm-independent `Ω(p log p)` minimax exact-recovery lower bound under
`Sampling.WithoutReplacement`:** for primes `q < p` with `17 ≤ p`, `n ≤ (p / 16) * log p`, and
any without-replacement family `S π_in`, EVERY estimator `A` suffers worst-case exact-recovery
error probability at least `1 / 4`. -/
theorem folded_withoutReplacement_minimax_exact_recovery_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod q))
    (hS : ∀ π_in : Equiv.Perm (ZMod p),
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) (S π_in))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π_in : Equiv.Perm (ZMod p), S π_in {d | A d ≠ relabelFoldedTarget π_in π_out} := by
  let L : (ZMod p × ZMod p → ZMod q) → Equiv.Perm (ZMod p) → ℝ :=
    fun f π_in => if f = relabelFoldedTarget π_in π_out then 0 else 1
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod q) (π_in : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → (1 : ℝ) ≤ L f π_in + L f (Equiv.swap u v * π_in) := by
    intro f π_in u v huv
    dsimp only [L]
    have hne := inputSwap_relabelFoldedTarget_ne hp hq hqp (by omega) π_in π_out huv
    by_cases h1 : f = relabelFoldedTarget π_in π_out
    · simp [h1, hne.symm]
    · split_ifs <;> norm_num
  have hinv : ∀ (π_in : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod q)
      {u v : ZMod p}, u ∈ absentInputTokens d → v ∈ absentInputTokens d →
      S (Equiv.swap u v * π_in) {d} = S π_in {d} := by
    intro π_in d u v hu hv
    rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic _ _) (hS _),
      withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic _ _) (hS _)]
    exact folded_map_singleton_swap_invariant _ π_in π_out d hu hv
  have hbound := folded_minimax_lower_bound_of_absent_tokens S hinv
    (fun π_in => folded_withoutReplacement_absent_tokens_ge_two_prob hp17 π_in π_out hn_small (hS π_in))
    hsep A
  have hlhs : ENNReal.ofReal (1 / 4 : ℝ) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [hlhs]
  refine hbound.trans_eq (iSup_congr fun π_in => ?_)
  have hind : (fun d => ENNReal.ofReal (L (A d) π_in)) =
      ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
    funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L, h1]
  rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]

/-- **Algorithm-independent `Ω(p log p)` minimax expected 0-1 risk lower bound under
`Sampling.WithoutReplacement`:** for primes `q < p` with `17 ≤ p`, `n ≤ (p / 16) * log p`, and
any without-replacement family `S π_in`, EVERY estimator `A` suffers worst-case expected
population 0-1 risk at least `q / (2 * p²)`. -/
theorem folded_withoutReplacement_minimax_risk_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    (S : Equiv.Perm (ZMod p) → Measure (Fin n → (ZMod p × ZMod p) × ZMod q))
    (hS : ∀ π_in : Equiv.Perm (ZMod p),
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) (S π_in))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal ((q : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) ≤
      ⨆ π_in : Equiv.Perm (ZMod p),
        ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
          ∂(S π_in) := by
  have hsep : ∀ (f : ZMod p × ZMod p → ZMod q) (π_in : Equiv.Perm (ZMod p)) {u v : ZMod p},
      u ≠ v → 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget (Equiv.swap u v * π_in) π_out) := by
    intro f π_in u v huv
    have hge : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out)
          (relabelFoldedTarget (Equiv.swap u v * π_in) π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp (by omega) π_in π_out huv
    exact hge.trans (foldedDisagreeFrac_triangle _ _ f)
  have hinv : ∀ (π_in : Equiv.Perm (ZMod p)) (d : Fin n → (ZMod p × ZMod p) × ZMod q)
      {u v : ZMod p}, u ∈ absentInputTokens d → v ∈ absentInputTokens d →
      S (Equiv.swap u v * π_in) {d} = S π_in {d} := by
    intro π_in d u v hu hv
    rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic _ _) (hS _),
      withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic _ _) (hS _)]
    exact folded_map_singleton_swap_invariant _ π_in π_out d hu hv
  have hbound := folded_minimax_lower_bound_of_absent_tokens S hinv
    (fun π_in => folded_withoutReplacement_absent_tokens_ge_two_prob hp17 π_in π_out hn_small (hS π_in))
    hsep A
  have hlhs : ENNReal.ofReal ((q : ℝ) / (2 * ((p : ℝ) * (p : ℝ)))) =
      ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [hlhs]; exact hbound

end MinimaxLift

/-! ## Section 7: `Objects.BatchSetup` Grounding, `Problems.TheoremFamily` & Kernel-Checked `Dominates` -/

section BatchSetupFamilies

variable {p q : ℕ} [NeZero p] [NeZero q]

private theorem deterministic_unique {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {κ : Kernel X Y} {f₁ f₂ : X → Y}
    (h₁ : Task.Deterministic κ f₁) (h₂ : Task.Deterministic κ f₂) : f₁ = f₂ := by
  funext x
  have hx : Measure.dirac (f₁ x) = Measure.dirac (f₂ x) := (h₁ x).symm.trans (h₂ x)
  have h2 := congrArg (fun μ : Measure Y => μ {f₁ x}) hx
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h2
  by_contra hne
  simp [Ne.symm hne] at h2

omit [NeZero p] [NeZero q] in
private theorem log_two_mul_foldedCard_le
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) {δ : ℝ} (hδ0 : 0 < δ) :
    Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤
      (p : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (q : ℝ) + Real.log (2 / δ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hM_le : (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) ≤
      (p : ℝ) ^ p * (q : ℝ) ^ q := by
    have hnat : (Nat.factorial p * Nat.factorial q) / 2 ≤ p ^ p * q ^ q := by
      calc (Nat.factorial p * Nat.factorial q) / 2
          ≤ Nat.factorial p * Nat.factorial q := Nat.div_le_self _ 2
        _ ≤ p ^ p * q ^ q := Nat.mul_le_mul (factorial_le_pow_self p) (factorial_le_pow_self q)
    exact_mod_cast hnat
  have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq.two_le
    have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
    exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
  have hprod_le : 2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ ≤
      ((p : ℝ) ^ p * (q : ℝ) ^ q) * (2 / δ) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hδ0.le
    nlinarith
  calc Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ)
      ≤ Real.log (((p : ℝ) ^ p * (q : ℝ) ^ q) * (2 / δ)) :=
        Real.log_le_log (by positivity) hprod_le
    _ = Real.log ((p : ℝ) ^ p * (q : ℝ) ^ q) + Real.log (2 / δ) :=
        Real.log_mul (by positivity) (by positivity)
    _ = Real.log ((p : ℝ) ^ p) + Real.log ((q : ℝ) ^ q) + Real.log (2 / δ) := by
        rw [Real.log_mul (by positivity) (by positivity)]
    _ = (p : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (q : ℝ) + Real.log (2 / δ) := by
        rw [Real.log_pow, Real.log_pow]

/-! ### Additional `BatchSetup` Regions (Contaminated & Selection-Biased) and Non-Vacuity -/

/-- Folded modular addition `BatchSetup` region under guarded Huber contamination at rate `ε`. -/
def foldedContaminatedRegion (p q : ℕ) [NeZero p] [NeZero q]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) (ε : ℝ≥0∞) :
    BatchRegion (ZMod p × ZMod p) (ZMod q) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    (∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out) ∧
    ∃ Q : Measure ((ZMod p × ZMod p) × ZMod q),
      Sampling.GuardedContaminated s.world.dataLaw Q ε s.sampling}

/-- Folded modular addition `BatchSetup` region under guarded selection bias with lower density
floor `c` on the true target graph. -/
def foldedSelectionBiasedRegion (p q : ℕ) [NeZero p] [NeZero q]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) (c : ℝ) :
    BatchRegion (ZMod p × ZMod p) (ZMod q) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    (∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out) ∧
    ∃ sel : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞,
      Sampling.GuardedSelectionBiased s.world.dataLaw sel s.sampling ∧
      ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
        ∀ x : ZMod p × ZMod p,
          ENNReal.ofReal c ≤ sel (x, fstar x) / ∫⁻ z, sel z ∂s.world.dataLaw}

/-- `foldedIIDRegion` embeds into `foldedContaminatedRegion` at contamination rate `ε = 0`. -/
theorem foldedIIDRegion_subset_contaminated_zero
    (p q : ℕ) [NeZero p] [NeZero q] (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    foldedIIDRegion p q O Θ U n ⊆ foldedContaminatedRegion p q O Θ U n 0 := by
  rintro s ⟨hP, π_in, π_out, htask, hIID⟩
  have hprobP : IsProbabilityMeasure s.world.population := hP.probability
  have hmk : IsMarkovKernel s.world.task := by
    rw [htask]; exact instIsMarkovKernelRelabelFoldedTask π_in π_out
  have hprobData : IsProbabilityMeasure s.world.dataLaw := by
    unfold World.dataLaw; infer_instance
  refine ⟨hP, ⟨π_in, π_out, htask⟩, s.world.dataLaw, ?_⟩
  exact
    { contaminated := Sampling.contaminated_zero.mpr hIID
      prob_clean := hprobData
      prob_noise := hprobData
      eps_le_one := zero_le_one }

/-- `foldedIIDRegion` embeds into `foldedSelectionBiasedRegion` at selection floor `c = 1`
(witnessed by the constant selection weight `sel := fun _ => 1`). -/
theorem foldedIIDRegion_subset_selectionBiased_one
    (p q : ℕ) [NeZero p] [NeZero q] (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    foldedIIDRegion p q O Θ U n ⊆ foldedSelectionBiasedRegion p q O Θ U n 1 := by
  rintro s ⟨hP, π_in, π_out, htask, hIID⟩
  have hprobP : IsProbabilityMeasure s.world.population := hP.probability
  have hmk : IsMarkovKernel s.world.task := by
    rw [htask]; exact instIsMarkovKernelRelabelFoldedTask π_in π_out
  have hprobData : IsProbabilityMeasure s.world.dataLaw := by
    unfold World.dataLaw; infer_instance
  refine ⟨hP, ⟨π_in, π_out, htask⟩, (1 : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞), ?_, ?_⟩
  · have hint : ∫⁻ z, (1 : (ZMod p × ZMod p) × ZMod q → ℝ≥0∞) z ∂s.world.dataLaw = 1 := by
      simp only [Pi.one_apply, lintegral_const, measure_univ, mul_one]
    refine
      { selectionBiased := ?_
        integral_ne_zero := by rw [hint]; exact one_ne_zero
        integral_ne_top := by rw [hint]; exact ENNReal.one_ne_top }
    unfold Sampling.SelectionBiased
    rw [hint, inv_one, one_smul, withDensity_one]
    exact hIID
  · intro _ _ _
    simp only [Pi.one_apply, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one, div_one,
      le_refl]

/-- Tier-A `WellPosedWitnessed` non-vacuity of `foldedContaminatedRegion` at `ε = 0`. -/
theorem foldedContaminatedRegion_zero_wellPosedWitnessed
    (p qMod : ℕ) [NeZero p] [NeZero qMod] (n : ℕ) :
    WellPosedWitnessed
      (foldedContaminatedRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
        (ZMod p × ZMod p → ZMod qMod) n 0) :=
  (foldedIIDRegion_wellPosedWitnessed p qMod n).mono
    (foldedIIDRegion_subset_contaminated_zero p qMod _ _ _ n)

/-- Tier-A `WellPosedWitnessed` non-vacuity of `foldedSelectionBiasedRegion` at `c = 1`. -/
theorem foldedSelectionBiasedRegion_one_wellPosedWitnessed
    (p qMod : ℕ) [NeZero p] [NeZero qMod] (n : ℕ) :
    WellPosedWitnessed
      (foldedSelectionBiasedRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
        (ZMod p × ZMod p → ZMod qMod) n 1) :=
  (foldedIIDRegion_wellPosedWitnessed p qMod n).mono
    (foldedIIDRegion_subset_selectionBiased_one p qMod _ _ _ n)

/-- Tier-A `WellPosedWitnessed` non-vacuity of the unified region `foldedRegion ∪ foldedIIDRegion`. -/
theorem foldedUnifiedRegion_wellPosedWitnessed
    (p qMod : ℕ) [NeZero p] [NeZero qMod] (n : ℕ) :
    WellPosedWitnessed
      (foldedRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
          (ZMod p × ZMod p → ZMod qMod) n ∪
        foldedIIDRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
          (ZMod p × ZMod p → ZMod qMod) n) :=
  (foldedIIDRegion_wellPosedWitnessed p qMod n).mono Set.subset_union_right

/-! ### First-Class `Problems.TheoremFamily` Exports Grounded on `Objects.BatchSetup` -/

section Families

variable (O Θ U : Type*) [MeasurableSpace U]

/-- Sharp hypergeometric without-replacement uniform generalization `TheoremFamily` grounded on
`Assumptions.Instances.ModArith.foldedRegion`. -/
def foldedWoRHypergeom_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h fstar} ≤
        ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) *
            (((p * p - Nat.ceil (ε * ((p * p : ℕ) : ℝ))).descFactorial n : ℝ) /
              ((p * p).descFactorial n : ℝ)))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨_, π_in, π_out, htask, hG⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    rw [hfeq]
    exact folded_withoutReplacement_hypergeom_bound hp hq hqp π_in π_out hG ε

/-- Exponential without-replacement uniform generalization `TheoremFamily` grounded on
`Assumptions.Instances.ModArith.foldedRegion`. -/
def foldedWoRUniform_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h fstar} ≤
        ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨_, π_in, π_out, htask, hG⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    rw [hfeq]
    exact folded_withoutReplacement_uniform_bound hp hq hqp π_in π_out hG ε

/-- PAC sample-complexity `TheoremFamily` grounded on `Assumptions.Instances.ModArith.foldedRegion`. -/
def foldedWoRPAC_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    (1 / ε) * Real.log ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ) →
      ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
        s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
            ε < foldedDisagreeFrac h fstar} ≤
          ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨_, π_in, π_out, htask, hG⟩ hsample fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    rw [hfeq]
    exact folded_withoutReplacement_pac_bound hp hq hqp π_in π_out hG hε hδ hsample

/-- IID uniform generalization `TheoremFamily` grounded on
`Assumptions.Instances.ModArith.foldedIIDRegion`. -/
def foldedIIDUniform_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedIIDRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h fstar} ≤
        ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, π_in, π_out, htask, hIID⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hS : s.sampling = foldedIidDatasetLaw p q π_in π_out n := by
      rw [hIID]
      unfold World.dataLaw foldedIidDatasetLaw foldedIidExampleLaw
      rw [hP, htask]
    rw [hfeq, hS]
    exact folded_iid_uniform_bound hp hq hqp π_in π_out n ε

/-- Unified without-replacement ∪ IID uniform generalization `TheoremFamily` dominating both
`foldedRegion` and `foldedIIDRegion`. -/
def foldedUnifiedUniform_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n ∪ foldedIIDRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h fstar} ≤
        ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s (hsWoR | hsIID)
    · exact (foldedWoRUniform_theoremFamily O Θ U hp hq hqp n ε).proved s hsWoR
    · exact (foldedIIDUniform_theoremFamily O Θ U hp hq hqp n ε).proved s hsIID

/-- Exact hypergeometric single-hypothesis survival `TheoremFamily` on `foldedRegion`. -/
def foldedWoRSingleSurvival_theoremFamily (n : ℕ) (h : ZMod p × ZMod p → ZMod q) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∀ i, h (d i).1 = (d i).2} ≤
        ENNReal.ofReal
          (((p * p - foldedDisagreeCount h fstar).descFactorial n : ℝ) /
            ((p * p).descFactorial n : ℝ))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨_, π_in, π_out, htask, hG⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
    rw [hfeq, withoutReplacement_zero_empRisk_eq hG.le_card
      (relabelFoldedTask_deterministic π_in π_out) hG.withoutReplacement h, hXcard]
    rfl

/-- IID power-rate single-hypothesis survival `TheoremFamily` on `foldedRegion` (dominated by
`foldedWoRSingleSurvival_theoremFamily`). -/
def foldedWoRSingleIIDRate_theoremFamily (n : ℕ) (h : ZMod p × ZMod p → ZMod q) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∀ i, h (d i).1 = (d i).2} ≤
        ENNReal.ofReal ((1 - foldedDisagreeFrac h fstar) ^ n)
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨_, π_in, π_out, htask, hG⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hn : n ≤ p * p := by
      have hcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
      exact hcard ▸ hG.le_card
    rw [hfeq]
    calc s.sampling {d | ∀ i, h (d i).1 = (d i).2}
        ≤ foldedIidDatasetLaw p q π_in π_out n {d | ∀ i, h (d i).1 = (d i).2} :=
          folded_withoutReplacement_le_iid_zero_empErr π_in π_out hn hG.withoutReplacement h
      _ = ENNReal.ofReal ((1 - foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) ^ n) :=
          folded_iid_zero_empErr_eq π_in π_out n h

/-- Exponential-rate single-hypothesis survival `TheoremFamily` on `foldedRegion`. -/
def foldedWoRSingleExpRate_theoremFamily (n : ℕ) (h : ZMod p × ZMod p → ZMod q) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∀ i, h (d i).1 = (d i).2} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * foldedDisagreeFrac h fstar))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    intro s hs fstar hf
    exact ((foldedWoRSingleIIDRate_theoremFamily O Θ U n h).proved s hs fstar hf).trans
      (ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp (foldedDisagreeFrac_le_one h fstar) n))

/-- Exact IID power-rate single-hypothesis survival `TheoremFamily` on `foldedIIDRegion`. -/
def foldedIIDSingleSurvival_theoremFamily (n : ℕ) (h : ZMod p × ZMod p → ZMod q) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedIIDRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∀ i, h (d i).1 = (d i).2} ≤
        ENNReal.ofReal ((1 - foldedDisagreeFrac h fstar) ^ n)
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, π_in, π_out, htask, hIID⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hS : s.sampling = foldedIidDatasetLaw p q π_in π_out n := by
      rw [hIID]
      unfold World.dataLaw foldedIidDatasetLaw foldedIidExampleLaw
      rw [hP, htask]
    rw [hfeq, hS, folded_iid_zero_empErr_eq]

/-- Exponential-rate single-hypothesis survival `TheoremFamily` on `foldedIIDRegion`. -/
def foldedIIDSingleExpRate_theoremFamily (n : ℕ) (h : ZMod p × ZMod p → ZMod q) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedIIDRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∀ i, h (d i).1 = (d i).2} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * foldedDisagreeFrac h fstar))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    intro s hs fstar hf
    exact ((foldedIIDSingleSurvival_theoremFamily O Θ U n h).proved s hs fstar hf).trans
      (ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp (foldedDisagreeFrac_le_one h fstar) n))

/-- Huber contamination `n * ε` dataset TV `TheoremFamily` on `foldedContaminatedRegion`. -/
def foldedContaminatedTV_theoremFamily (n : ℕ) (ε : ℝ≥0∞) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedContaminatedRegion p q O Θ U n ε
  conclusion := fun s =>
    Probability.tvDist (StatLean.StatisticalLearning.sampleLaw s.world.dataLaw n) s.sampling ≤
      (n : ℝ≥0∞) * ε
  family := .robustness
  signature :=
    { observable := .distributionDiscrepancy
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨π_in, π_out, htask⟩, Q, hG⟩
    have hdata : s.world.dataLaw = foldedIidExampleLaw p q π_in π_out := by
      unfold World.dataLaw foldedIidExampleLaw
      rw [hP, htask]
    have hG' : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε s.sampling :=
      hdata ▸ hG
    rw [hdata]
    exact folded_contaminated_tv_le π_in π_out hG'

/-- Robust min-Hamming-error recovery `TheoremFamily` on `foldedContaminatedRegion` with exact
log-cardinality sample threshold `(18 / Δ) * log (2 * ((p! * q!) / 2) / δ)`. -/
def foldedContaminatedRecovery_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε : ℝ≥0∞} {Δ δ : ℝ} (hΔ : 0 < Δ) (hε : ε ≤ ENNReal.ofReal (Δ / 6))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedContaminatedRegion p q O Θ U n ε
  conclusion := fun s =>
    (18 / Δ) * Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ) →
      ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
        s.sampling {d | ∃ h ∈ foldedHypothesisClass p q,
            Δ ≤ foldedDisagreeFrac h fstar ∧
            foldedEmpErrRate d h ≤ foldedEmpErrRate d fstar} ≤
          ENNReal.ofReal δ
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨π_in, π_out, htask⟩, Q, hG⟩ hsample fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hdata : s.world.dataLaw = foldedIidExampleLaw p q π_in π_out := by
      unfold World.dataLaw foldedIidExampleLaw
      rw [hP, htask]
    have hG' : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε s.sampling :=
      hdata ▸ hG
    rw [hfeq]
    exact folded_contaminated_minEmpErr_recovery_bound hp hq hqp π_in π_out hG' hΔ hε hδ0 hδ1 hsample

/-- Explicit `O((p log p + q log q + log (2 / δ)) / Δ)` robust recovery `TheoremFamily` on
`foldedContaminatedRegion` (dominated by `foldedContaminatedRecovery_theoremFamily`). -/
def foldedContaminatedRecoveryPow_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε : ℝ≥0∞} {Δ δ : ℝ} (hΔ : 0 < Δ) (hε : ε ≤ ENNReal.ofReal (Δ / 6))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedContaminatedRegion p q O Θ U n ε
  conclusion := fun s =>
    (18 / Δ) * ((p : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (q : ℝ) +
        Real.log (2 / δ)) ≤ (n : ℝ) →
      ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
        s.sampling {d | ∃ h ∈ foldedHypothesisClass p q,
            Δ ≤ foldedDisagreeFrac h fstar ∧
            foldedEmpErrRate d h ≤ foldedEmpErrRate d fstar} ≤
          ENNReal.ofReal δ
  family := .robustness
  signature :=
    { observable := .perturbationRobustness
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    intro s hs hsample
    have hsample' :
        (18 / Δ) * Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (log_two_mul_foldedCard_le hp hq hqp hδ0) (by positivity)).trans
        hsample
    exact (foldedContaminatedRecovery_theoremFamily O Θ U hp hq hqp n hΔ hε hδ0 hδ1).proved
      s hs hsample'

/-- Selection-biased uniform generalization `TheoremFamily` grounded on
`foldedSelectionBiasedRegion` with effective sample size `c * n`. -/
def foldedSelectionBiasedUniform_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ε : ℝ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedSelectionBiasedRegion p q O Θ U n c
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, (∀ i, h (d i).1 = (d i).2) ∧
          ε < foldedDisagreeFrac h fstar} ≤
        ENNReal.ofReal
          ((((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * c * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨π_in, π_out, htask⟩, sel, hG, hlow⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hdata : s.world.dataLaw = foldedIidExampleLaw p q π_in π_out := by
      unfold World.dataLaw foldedIidExampleLaw
      rw [hP, htask]
    have hG' : Sampling.GuardedSelectionBiased (foldedIidExampleLaw p q π_in π_out) sel s.sampling :=
      hdata ▸ hG
    have hlow' : ∀ x : ZMod p × ZMod p,
        ENNReal.ofReal c ≤
          sel (x, relabelFoldedTarget π_in π_out x) /
            ∫⁻ z, sel z ∂foldedIidExampleLaw p q π_in π_out := by
      intro x
      have hx := hlow fstar hf x
      rw [hfeq, hdata] at hx
      exact hx
    rw [hfeq]
    exact folded_selectionBiased_uniform_bound hp hq hqp π_in π_out hG' hc0 hc1 hlow' ε

/-- `Ω(p log p)` missing-symbol version-space ambiguity lower-bound `TheoremFamily` grounded on
`Assumptions.Instances.ModArith.foldedRegion`. -/
def foldedWoRMissingSymbolLower_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      ENNReal.ofReal (1 / 2) ≤
        s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ fstar ∧
            ∀ i, h (d i).1 = (d i).2}
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .lower }
  proved := by
    rintro s ⟨_, π_in, π_out, htask, hG⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    rw [hfeq]
    exact folded_withoutReplacement_recovery_lower_bound hp hq hqp hp17 π_in π_out hn_small
      hG.withoutReplacement

/-- `Ω(p log p)` missing-symbol version-space ambiguity lower-bound `TheoremFamily` grounded on
`Assumptions.Instances.ModArith.foldedIIDRegion`. -/
def foldedIIDMissingSymbolLower_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedIIDRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      ENNReal.ofReal (1 / 2) ≤
        s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ fstar ∧
            ∀ i, h (d i).1 = (d i).2}
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .lower }
  proved := by
    rintro s ⟨hP, π_in, π_out, htask, hIID⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hS : s.sampling = foldedIidDatasetLaw p q π_in π_out n := by
      rw [hIID]
      unfold World.dataLaw foldedIidDatasetLaw foldedIidExampleLaw
      rw [hP, htask]
    rw [hfeq, hS]
    exact folded_iid_recovery_lower_bound hp hq hqp hp17 π_in π_out hn_small

/-! ### Kernel-Checked Intra-File `Problems.Dominates` Edges -/

/-- **Kernel-checked dominance (`hypergeom ⪰ exp` on `foldedRegion`):** the falling-factorial
hypergeometric bound dominates the exponential finite-class bound on `foldedRegion`. -/
theorem foldedWoRHypergeom_dominates_uniform
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    Dominates
      (foldedWoRHypergeom_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec
      (foldedWoRUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s hs hhyp fstar hf => ?_⟩
  rcases hs with ⟨_, π_in, π_out, _, hG⟩
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hn : n ≤ p * p := hXcard ▸ hG.le_card
  exact (hhyp fstar hf).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hypergeom_ceil_le_exp hG.pos_n hn ε) (Nat.cast_nonneg _)))

/-- **Kernel-checked dominance (`exp ⪰ PAC` on `foldedRegion`):** the exponential uniform bound
dominates the PAC sample-complexity bound on `foldedRegion`. -/
theorem foldedWoRUniform_dominates_pac
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Dominates
      (foldedWoRUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec
      (foldedWoRPAC_theoremFamily O Θ U hp hq hqp n hε hδ).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hhyp hsample fstar hf => ?_⟩
  have hM_pos : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
    have hp3 : 3 ≤ p := by have := hq.two_le; omega
    have hpf : 6 ≤ p.factorial := (by decide : 6 = Nat.factorial 3) ▸ Nat.factorial_le hp3
    have hqf : 2 ≤ q.factorial := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hq.two_le
    have h12 : 12 ≤ p.factorial * q.factorial := by nlinarith
    exact_mod_cast (by omega : 0 < (p.factorial * q.factorial) / 2)
  set M : ℝ := (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)
  have hlog : Real.log (M / δ) ≤ (n : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hsample hε.le
    have hcancel : (1 / ε) * Real.log (M / δ) * ε = Real.log (M / δ) := by
      field_simp [hε.ne']
    linarith
  have hexp_le : M * Real.exp (-(n : ℝ) * ε) ≤ δ := by
    calc M * Real.exp (-(n : ℝ) * ε)
        ≤ M * Real.exp (-Real.log (M / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM_pos.le
      _ = M * (Real.exp (Real.log (M / δ)))⁻¹ := by rw [Real.exp_neg]
      _ = M * (M / δ)⁻¹ := by rw [Real.exp_log (div_pos hM_pos hδ)]
      _ = δ := by field_simp [hM_pos.ne', hδ.ne']
  exact (hhyp fstar hf).trans (ENNReal.ofReal_le_ofReal hexp_le)

/-- **Kernel-checked dominance (`hypergeom ⪰ PAC` on `foldedRegion`):** transitivity along the
hypergeometric → exponential → PAC chain. -/
theorem foldedWoRHypergeom_dominates_pac
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Dominates
      (foldedWoRHypergeom_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec
      (foldedWoRPAC_theoremFamily O Θ U hp hq hqp n hε hδ).toClaimSpec :=
  (foldedWoRHypergeom_dominates_uniform O Θ U hp hq hqp n ε).trans
    (foldedWoRUniform_dominates_pac O Θ U hp hq hqp n hε hδ)

/-- **Kernel-checked dominance (`unified ⪰ WoR`):** the unified `foldedRegion ∪ foldedIIDRegion`
uniform bound dominates the without-replacement uniform bound. -/
theorem foldedUnifiedUniform_dominates_wor
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    Dominates
      (foldedUnifiedUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec
      (foldedWoRUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec :=
  ⟨Set.subset_union_left, fun _ _ h => h⟩

/-- **Kernel-checked dominance (`unified ⪰ IID`):** the unified `foldedRegion ∪ foldedIIDRegion`
uniform bound dominates the IID uniform bound. -/
theorem foldedUnifiedUniform_dominates_iid
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    Dominates
      (foldedUnifiedUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec
      (foldedIIDUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec :=
  ⟨Set.subset_union_right, fun _ _ h => h⟩

omit q [NeZero q] in
/-- **Kernel-checked dominance (`WoR survival ⪰ IID power rate`):** on `foldedRegion`, the exact
without-replacement hypergeometric survival bound dominates the IID `(1 - d)^n` survival rate. -/
theorem foldedWoRSingleSurvival_dominates_iidRate {qMod : ℕ} [NeZero qMod]
    (n : ℕ) (h : ZMod p × ZMod p → ZMod qMod) :
    Dominates
      (foldedWoRSingleSurvival_theoremFamily O Θ U n h).toClaimSpec
      (foldedWoRSingleIIDRate_theoremFamily O Θ U n h).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s hs hhyp fstar hf => ?_⟩
  rcases hs with ⟨_, π_in, π_out, _, hG⟩
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hpp_pos : 0 < p * p := Nat.mul_pos (NeZero.pos p) (NeZero.pos p)
  have hn : n ≤ p * p := hXcard ▸ hG.le_card
  have hratio :
      ((p * p - foldedDisagreeCount h fstar).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ) ≤
        (1 - foldedDisagreeFrac h fstar) ^ n := by
    have hle := descFactorial_div_le_pow hpp_pos (foldedDisagreeCount_le h fstar) hn
    simpa only [foldedDisagreeFrac, Nat.cast_mul] using hle
  exact (hhyp fstar hf).trans (ENNReal.ofReal_le_ofReal hratio)

omit q [NeZero q] in
/-- **Kernel-checked dominance (`IID power rate ⪰ exp rate` on `foldedRegion`):**
`(1 - d)^n` dominates `exp (-n * d)`. -/
theorem foldedWoRSingleIIDRate_dominates_expRate {qMod : ℕ} [NeZero qMod]
    (n : ℕ) (h : ZMod p × ZMod p → ZMod qMod) :
    Dominates
      (foldedWoRSingleIIDRate_theoremFamily O Θ U n h).toClaimSpec
      (foldedWoRSingleExpRate_theoremFamily O Θ U n h).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hhyp fstar hf => ?_⟩
  exact (hhyp fstar hf).trans
    (ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp (foldedDisagreeFrac_le_one h fstar) n))

omit q [NeZero q] in
/-- **Kernel-checked dominance (`IID survival ⪰ exp rate` on `foldedIIDRegion`):**
exact IID `(1 - d)^n` survival dominates `exp (-n * d)`. -/
theorem foldedIIDSingleSurvival_dominates_expRate {qMod : ℕ} [NeZero qMod]
    (n : ℕ) (h : ZMod p × ZMod p → ZMod qMod) :
    Dominates
      (foldedIIDSingleSurvival_theoremFamily O Θ U n h).toClaimSpec
      (foldedIIDSingleExpRate_theoremFamily O Θ U n h).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hhyp fstar hf => ?_⟩
  exact (hhyp fstar hf).trans
    (ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp (foldedDisagreeFrac_le_one h fstar) n))

/-- **Cross-regime kernel-checked dominance (`SelectionBiased (c = 1) ⪰ IID`):**
the bounded-below selection-biased uniform bound at `c = 1` dominates the IID uniform bound on
`Objects.BatchSetup`. -/
theorem foldedSelectionBiasedUniform_c1_dominates_iid
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ) (ε : ℝ) :
    Dominates
      (foldedSelectionBiasedUniform_theoremFamily O Θ U hp hq hqp n
        (c := 1) zero_lt_one le_rfl ε).toClaimSpec
      (foldedIIDUniform_theoremFamily O Θ U hp hq hqp n ε).toClaimSpec := by
  refine ⟨foldedIIDRegion_subset_selectionBiased_one p q O Θ U n, fun s _ hhyp fstar hf => ?_⟩
  simpa only [mul_one] using hhyp fstar hf

/-- **Kernel-checked dominance (`log |H| ⪰ p log p + q log q` under Huber contamination):**
the exact log-cardinality robust recovery bound dominates the `O((p log p + q log q + log (2 / δ)) / Δ)`
corollary on `foldedContaminatedRegion`. -/
theorem foldedContaminatedRecovery_dominates_pow
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε : ℝ≥0∞} {Δ δ : ℝ} (hΔ : 0 < Δ) (hε : ε ≤ ENNReal.ofReal (Δ / 6))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Dominates
      (foldedContaminatedRecovery_theoremFamily O Θ U hp hq hqp n hΔ hε hδ0 hδ1).toClaimSpec
      (foldedContaminatedRecoveryPow_theoremFamily O Θ U hp hq hqp n hΔ hε hδ0 hδ1).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hhyp hsample => hhyp ?_⟩
  exact (mul_le_mul_of_nonneg_left (log_two_mul_foldedCard_le hp hq hqp hδ0) (by positivity)).trans
    hsample

end Families

end BatchSetupFamilies

end OpenTheory.Theorems.Instances.ModArith.FoldedModAdd
