import Objects.Setup
import Objects.Derived
import Objects.Objective.LossAtom
import Assumptions.Instances.ModArith
import Assumptions.World.Sampling
import Problems.Dominance
import Problems.Guarantees
import Foundations.Probability.TotalVariation
import Theorems.Generalization.WithoutReplacement
import Theorems.Generalization.ExpandedAssumptions
import Theorems.Instances.ModArith.RelabelledModAdd
import Theorems.Instances.ModArith.RelabelledModAddSampling
import Theorems.Instances.ModArith.FoldedModAdd
import Theorems.Instances.ModArith.Architectures
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Modular-Addition Specializations of Expanded Assumption Families

Layer 5 (`Theorems.Instances.ModArith.ExpandedAssumptions`) upgrades legacy
`Theory/Instances/ModArith/ModArithExpandedAssumptions.lean` directly onto the Stage 2/3 spine
(`Objects.{AdvOnlineSetup, FamilySetup, AdaptSetup}`, `Objects.Derived.{seqRegret,
worstCaseRegret, minimaxRegret, ennRisk, ennClassRisk}`, `Assumptions.Instances.ModArith`,
`Theorems.Generalization.{ExpandedAssumptions, WithoutReplacement}`,
`Theorems.Instances.ModArith.{RelabelledModAdd, RelabelledModAddSampling, FoldedModAdd,
Architectures}`, and `Problems.{TheoremFamily, Dominates}`):

1. **Adversarial Online Learning (`Objects.AdvOnlineSetup`, `Objects.Derived.minimaxRegret`)**:
   - Halving mistake & `worstCaseRegret` upper bounds (`O(p log p)` for Task 1,
     `O(p log p + q log q)` for Task 2);
   - Explicit oblivious shattered set of size `(p - 1) / 4` (`task1_shattered_set`);
   - Sharp `p - 3` adaptive-adversary lower bound (`task1_adversarial_online_mistake_lower_bound`,
     `task1_advOnline_minimaxRegret_ge`) dominating the shattered-set bound.
2. **Block-Independent & Approximate `β`-Mixing Non-IID Generalization**:
   - Upgraded from legacy exact block-subsampling to both `BetaMixing` (total-variation mixing
     error `β`) and `BlockIndependent` (`β = 0`), covering Task-1 PAC (`(p! / φ(p)) e^{-(n/τ)ε} + β`),
     sharp `Θ(τ p log p)` Task-1 exact recovery (`≤ δ + β`), and Task-2 PAC
     (`((p! q!) / 2) e^{-(n/τ)ε} + β`).
3. **Asymptotic `Filter.Tendsto` Scaling Laws on Native Index-Dependent `Objects.FamilySetup ℕ`**:
   - Uses `FamilySetup ℕ` natively with index-dependent `inSpace p := ZMod (max p 1) × ZMod (max p 1)`
     and `labelSpace p = outSpace p = ZMod (max p 1)` (eliminating the legacy `ℕ`-embedding hack!);
   - Proves the sharp `n / (p log p)` supercritical-vs-subcritical minimax phase transition
     (`task1_familySetup_phase_transition`).
4. **Gauge-Fixed Transfer Learning & Low-Rank Head Adaptation (`Objects.AdaptSetup`)**:
   - `q!`-size adapted hypothesis class (factor `p! / 2` compression vs. Task 2 from scratch),
     uniform `p`-independent `1 / q` disagreement margin, exact `q log (q! / δ)` and `q² log (q / δ)`
     sample-complexity bounds under both `WithoutReplacement` and `IID`, rank `≤ q` folding head,
     zero-risk `AdaptSetup` head transfer (`adaptEnnRisk δ* = 0` vs `1` at `zeroDelta`), and
     double parameter + unbounded sample-ratio separation over training Task 2 from scratch.
5. **Canonical `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates`**:
   - Exports 15 `TheoremFamily` records across all four families plus 7 kernel-checked
     `Problems.Dominates` edges (including `generalHalving ⪰ task1AdvOnline`,
     `task1SharpLower (p - 3) ⪰ task1ShatteredLower ((p - 1) / 4)`,
     `BetaMixing (β = 0) ⪰ BlockIndependent` on Task 1 PAC / exact recovery & Task 2 PAC,
     `transferHeadSampleComplexity (q log(q!/δ)) ⪰ Sq (q² log(q/δ))`, and
     `transferBeatsScratch ⪰ sampleSeparation`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Objective OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems
open OpenTheory.Probability
open OpenTheory.Theorems.Generalization.WithoutReplacement
open OpenTheory.Theorems.Generalization.ExpandedAssumptions
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddSampling
open OpenTheory.Theorems.Instances.ModArith.FoldedModAdd
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.ExpandedAssumptions

/-! ## Section 1: Adversarial Online Learning (`Objects.AdvOnlineSetup`) -/

section OnlineAdversarialModArith

/-- Finite Task-1 hypothesis class `relabelHypothesisClass p` as a `Finset`. -/
def task1HypothesisFinset (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p → ZMod p) :=
  Finset.univ.image (relabelTarget (p := p))

theorem task1HypothesisFinset_nonempty (p : ℕ) [NeZero p] :
    (task1HypothesisFinset p).Nonempty :=
  ⟨relabelTarget 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩

theorem card_task1HypothesisFinset (p : ℕ) [NeZero p] :
    (task1HypothesisFinset p).card = p.factorial / Nat.totient p := by
  have himg : (task1HypothesisFinset p).card = Nat.card (relabelHypothesisClass p) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simp [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range]
  rw [himg, card_relabelHypothesisClass p]

theorem foldedHypothesisFinset_nonempty (p q_out : ℕ) [NeZero p] [NeZero q_out] :
    (foldedHypothesisFinset p q_out).Nonempty :=
  ⟨relabelFoldedTarget 1 1, Finset.mem_image_of_mem _ (Finset.mem_univ (1, 1))⟩

/-- Helper natural-number log bound: `Nat.log 2 (m ^ m) ≤ m * (Nat.log 2 m + 1)`. -/
private theorem nat_log_two_pow_self_le (m : ℕ) :
    Nat.log 2 (m ^ m) ≤ m * (Nat.log 2 m + 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hpow : m ^ m < 2 ^ (m * (Nat.log 2 m + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left hlt hm
    exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) (pow_ne_zero m hm)).mpr hpow)

private theorem factorial_le_pow_nat (m : ℕ) : m.factorial ≤ m ^ m := by
  have haux : ∀ k : ℕ, k ≤ m → k.factorial ≤ m ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  exact haux m le_rfl

/-- **Theorem 1A (Task-1 Adversarial Online Mistake Bound — `O(p log p)`):**
on ANY realizable adversarial sequence for relabelled modular addition modulo `p`, the Halving
algorithm makes `M` mistakes satisfying `2 ^ M ≤ p! / φ(p)`, `M ≤ Nat.log 2 (p! / φ(p))`,
and `M ≤ p * (Nat.log 2 p + 1)`. -/
theorem task1_online_adversarial_mistake_bound (p : ℕ) [NeZero p]
    {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod p)
    (hreal : ∃ f ∈ relabelHypothesisClass p, ∀ t : Fin T, f (seq t).1 = (seq t).2) :
    2 ^ onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p.factorial / Nat.totient p ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        Nat.log 2 (p.factorial / Nat.totient p) ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p * (Nat.log 2 p + 1) := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p :=
    card_task1HypothesisFinset p
  have hrealH : ∃ hstar ∈ task1HypothesisFinset p, ∀ t : Fin T, hstar (seq t).1 = (seq t).2 := by
    obtain ⟨f, hf, hfit⟩ := hreal
    exact ⟨f, by simpa [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range] using hf, hfit⟩
  obtain ⟨hpow, hlog⟩ := halving_mistake_bound (task1HypothesisFinset p)
    (task1HypothesisFinset_nonempty p) seq hrealH
  rw [hcard] at hpow hlog
  have hle_pow : p.factorial / Nat.totient p ≤ p ^ p :=
    (Nat.div_le_self _ _).trans (factorial_le_pow_nat p)
  have hlog_le : Nat.log 2 (p.factorial / Nat.totient p) ≤ p * (Nat.log 2 p + 1) :=
    (Nat.log_mono_right hle_pow).trans (nat_log_two_pow_self_le p)
  exact ⟨hpow, hlog, hlog.trans hlog_le⟩

/-- **Task-1 Halving `worstCaseRegret` Bound on `Objects.AdvOnlineSetup`**. -/
theorem task1_advOnline_worstCaseRegret_le (p : ℕ) [NeZero p] (T : ℕ) :
    worstCaseRegret (realizableAdvOnlineSetup (task1HypothesisFinset p))
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) T ≤
      ENNReal.ofReal ((p * (Nat.log 2 p + 1) : ℕ) : ℝ) := by
  have hhalv := halving_advOnline_worstCaseRegret_le
    (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p) T
  have hlog_le : Nat.log 2 (task1HypothesisFinset p).card ≤ p * (Nat.log 2 p + 1) := by
    rw [card_task1HypothesisFinset p]
    exact (Nat.log_mono_right ((Nat.div_le_self _ _).trans (factorial_le_pow_nat p))).trans
      (nat_log_two_pow_self_le p)
  exact hhalv.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog_le))

/-- **Theorem 1B (Task-2 Adversarial Online Mistake Bound — `O(p log p + q log q)`):**
for primes `q < p`, on ANY realizable adversarial sequence for folded modular addition, the Halving
algorithm makes `M` mistakes satisfying `2 ^ M ≤ (p! * q!) / 2`, `M ≤ Nat.log 2 ((p! * q!) / 2)`,
and `M ≤ p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)`. -/
theorem task2_online_adversarial_mistake_bound {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod q)
    (hreal : ∃ f ∈ foldedHypothesisClass p q, ∀ t : Fin T, f (seq t).1 = (seq t).2) :
    2 ^ onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        (p.factorial * q.factorial) / 2 ∧
      onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        Nat.log 2 ((p.factorial * q.factorial) / 2) ∧
      onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) := by
  have hcard : (foldedHypothesisFinset p q).card = (p.factorial * q.factorial) / 2 :=
    card_foldedHypothesisFinset_prime hp hq hqp
  have hrealH : ∃ hstar ∈ foldedHypothesisFinset p q, ∀ t : Fin T, hstar (seq t).1 = (seq t).2 := by
    obtain ⟨f, hf, hfit⟩ := hreal
    exact ⟨f, (mem_foldedHypothesisFinset f).mpr hf, hfit⟩
  obtain ⟨hpow, hlog⟩ := halving_mistake_bound (foldedHypothesisFinset p q)
    (foldedHypothesisFinset_nonempty p q) seq hrealH
  rw [hcard] at hpow hlog
  have hltp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hltq : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hpp : p ^ p < 2 ^ (p * (Nat.log 2 p + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hltp (NeZero.ne p)
  have hqq : q ^ q < 2 ^ (q * (Nat.log 2 q + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hltq (NeZero.ne q)
  have hprod_lt : (p.factorial * q.factorial) / 2 <
      2 ^ (p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) := by
    calc (p.factorial * q.factorial) / 2
        ≤ p.factorial * q.factorial := Nat.div_le_self _ _
      _ ≤ p ^ p * q ^ q := Nat.mul_le_mul (factorial_le_pow_nat p) (factorial_le_pow_nat q)
      _ < 2 ^ (p * (Nat.log 2 p + 1)) * 2 ^ (q * (Nat.log 2 q + 1)) :=
          Nat.mul_lt_mul_of_lt_of_lt hpp hqq
      _ = 2 ^ (p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) := (pow_add 2 _ _).symm
  have hlog_le : Nat.log 2 ((p.factorial * q.factorial) / 2) ≤
      p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) := by
    by_cases h0 : (p.factorial * q.factorial) / 2 = 0
    · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hprod_lt)
  exact ⟨hpow, hlog, hlog.trans hlog_le⟩

/-- **Task-2 Halving `worstCaseRegret` Bound on `Objects.AdvOnlineSetup`**. -/
theorem task2_advOnline_worstCaseRegret_le {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (T : ℕ) :
    worstCaseRegret (realizableAdvOnlineSetup (foldedHypothesisFinset p q))
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) T ≤
      ENNReal.ofReal ((p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) : ℕ) : ℝ) := by
  have hhalv := halving_advOnline_worstCaseRegret_le
    (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q) T
  have hcard : (foldedHypothesisFinset p q).card = (p.factorial * q.factorial) / 2 :=
    card_foldedHypothesisFinset_prime hp hq hqp
  have hltp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hltq : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hpp : p ^ p < 2 ^ (p * (Nat.log 2 p + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left hltp (NeZero.ne p)
  have hqq : q ^ q < 2 ^ (q * (Nat.log 2 q + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left hltq (NeZero.ne q)
  have hprod_lt : (p.factorial * q.factorial) / 2 <
      2 ^ (p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) := by
    calc (p.factorial * q.factorial) / 2
        ≤ p.factorial * q.factorial := Nat.div_le_self _ _
      _ ≤ p ^ p * q ^ q := Nat.mul_le_mul (factorial_le_pow_nat p) (factorial_le_pow_nat q)
      _ < 2 ^ (p * (Nat.log 2 p + 1)) * 2 ^ (q * (Nat.log 2 q + 1)) :=
          Nat.mul_lt_mul_of_lt_of_lt hpp hqq
      _ = 2 ^ (p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) := (pow_add 2 _ _).symm
  have hlog_le : Nat.log 2 (foldedHypothesisFinset p q).card ≤
      p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) := by
    rw [hcard]
    by_cases h0 : (p.factorial * q.factorial) / 2 = 0
    · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hprod_lt)
  exact hhalv.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog_le))

/-- Explicit shattered input points of size `(p - 1) / 4` for Task 1. -/
def task1ShatteredPts (p : ℕ) [NeZero p] : Fin ((p - 1) / 4) → ZMod p × ZMod p :=
  fun i => (((2 * ((p - 1) / 4) : ℕ) : ZMod p), ((1 + 2 * i.val : ℕ) : ZMod p))

/-- Explicit shattered output label pairs of size `(p - 1) / 4` for Task 1. -/
def task1ShatteredPair (p : ℕ) [NeZero p] : Fin ((p - 1) / 4) → ZMod p × ZMod p :=
  fun i =>
    (((2 * ((p - 1) / 4) + 1 + 2 * i.val : ℕ) : ZMod p),
      ((2 * ((p - 1) / 4) + 2 + 2 * i.val : ℕ) : ZMod p))

/-- **Task-1 Explicit Oblivious Shattered Set of Size `d = (p - 1) / 4`:**
fixing the base interval `{0, ..., 2 * d}` and toggling `d` disjoint pairs
`(2 * d + 1 + 2 * i, 2 * d + 2 + 2 * i)` via disjoint transpositions shatters `task1ShatteredPts p`
across `relabelHypothesisClass p`. -/
theorem task1_shattered_set (p : ℕ) [NeZero p] :
    (∀ i : Fin ((p - 1) / 4), (task1ShatteredPair p i).1 ≠ (task1ShatteredPair p i).2) ∧
      ∀ b : Fin ((p - 1) / 4) → Bool, ∃ f ∈ relabelHypothesisClass p,
        ∀ i : Fin ((p - 1) / 4),
          f (task1ShatteredPts p i) =
            if b i then (task1ShatteredPair p i).2 else (task1ShatteredPair p i).1 := by
  set d : ℕ := (p - 1) / 4
  have h4d : 4 * d < p := by
    have hp0 : 0 < p := NeZero.pos p
    dsimp only [d]
    omega
  constructor
  · intro i heq
    have hv := congrArg ZMod.val heq
    have hlt1 : 2 * d + 1 + 2 * i.val < p := by omega
    have hlt2 : 2 * d + 2 + 2 * i.val < p := by omega
    dsimp only [task1ShatteredPair] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    omega
  · intro b
    let swapFn : ZMod p → ZMod p := fun x =>
      if hge : 2 * d + 1 ≤ x.val then
        if hlt : (x.val - (2 * d + 1)) / 2 < d then
          if b ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ then
            if (x.val - (2 * d + 1)) % 2 = 0 then ((x.val + 1 : ℕ) : ZMod p)
            else ((x.val - 1 : ℕ) : ZMod p)
          else x
        else x
      else x
    have hswap_invol : ∀ x : ZMod p, swapFn (swapFn x) = x := by
      intro x
      dsimp only [swapFn]
      by_cases hge : 2 * d + 1 ≤ x.val
      · simp only [hge, ↓reduceDIte]
        by_cases hlt : (x.val - (2 * d + 1)) / 2 < d
        · simp only [hlt, ↓reduceDIte]
          by_cases hbi : b ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ = true
          · simp only [hbi, ↓reduceIte]
            by_cases heven : (x.val - (2 * d + 1)) % 2 = 0
            · simp only [heven, ↓reduceIte]
              have hxlt : x.val + 1 < p := by omega
              have hv : (((x.val + 1 : ℕ) : ZMod p)).val = x.val + 1 := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
              have hge' : 2 * d + 1 ≤ x.val + 1 := by omega
              have hdiv : (x.val + 1 - (2 * d + 1)) / 2 = (x.val - (2 * d + 1)) / 2 := by omega
              have hlt' : (x.val + 1 - (2 * d + 1)) / 2 < d := by rw [hdiv]; exact hlt
              have hmod' : ¬ (x.val + 1 - (2 * d + 1)) % 2 = 0 := by omega
              have hidx' : (⟨(x.val + 1 - (2 * d + 1)) / 2, hlt'⟩ : Fin d) =
                  ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ := Fin.ext hdiv
              simp only [hv, hge', hlt', ↓reduceDIte, hidx', hbi, hmod', ↓reduceIte,
                Nat.add_sub_cancel, ZMod.natCast_zmod_val]
            · simp only [heven, ↓reduceIte]
              have hxlt : x.val - 1 < p := by have := ZMod.val_lt x; omega
              have hv : (((x.val - 1 : ℕ) : ZMod p)).val = x.val - 1 := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
              have hge' : 2 * d + 1 ≤ x.val - 1 := by omega
              have hdiv : (x.val - 1 - (2 * d + 1)) / 2 = (x.val - (2 * d + 1)) / 2 := by omega
              have hlt' : (x.val - 1 - (2 * d + 1)) / 2 < d := by rw [hdiv]; exact hlt
              have hmod' : (x.val - 1 - (2 * d + 1)) % 2 = 0 := by omega
              have hidx' : (⟨(x.val - 1 - (2 * d + 1)) / 2, hlt'⟩ : Fin d) =
                  ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ := Fin.ext hdiv
              have hsubadd : x.val - 1 + 1 = x.val := by omega
              simp only [hv, hge', hlt', ↓reduceDIte, hidx', hbi, hmod', ↓reduceIte,
                hsubadd, ZMod.natCast_zmod_val]
          · simp only [hbi, Bool.false_eq_true, ↓reduceIte, hge, hlt, ↓reduceDIte]
        · simp only [hlt, hge, ↓reduceDIte]
      · simp only [hge, ↓reduceDIte]
    let π : Equiv.Perm (ZMod p) :=
      { toFun := swapFn
        invFun := swapFn
        left_inv := hswap_invol
        right_inv := hswap_invol }
    refine ⟨relabelTarget π, ⟨π, rfl⟩, fun i => ?_⟩
    have ha_val : ((2 * d : ℕ) : ZMod p).val = 2 * d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hb_val : ((1 + 2 * i.val : ℕ) : ZMod p).val = 1 + 2 * i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hfix_a : π.symm ((2 * d : ℕ) : ZMod p) = ((2 * d : ℕ) : ZMod p) := by
      change swapFn ((2 * d : ℕ) : ZMod p) = _
      dsimp only [swapFn]
      have hnot : ¬ (2 * d + 1 ≤ ((2 * d : ℕ) : ZMod p).val) := by rw [ha_val]; omega
      simp only [hnot, ↓reduceDIte]
    have hfix_b : π.symm ((1 + 2 * i.val : ℕ) : ZMod p) = ((1 + 2 * i.val : ℕ) : ZMod p) := by
      change swapFn ((1 + 2 * i.val : ℕ) : ZMod p) = _
      dsimp only [swapFn]
      have hnot : ¬ (2 * d + 1 ≤ ((1 + 2 * i.val : ℕ) : ZMod p).val) := by rw [hb_val]; omega
      simp only [hnot, ↓reduceDIte]
    have hsum : ((2 * d : ℕ) : ZMod p) + ((1 + 2 * i.val : ℕ) : ZMod p) =
        ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p) := by
      push_cast; ring
    change π (π.symm ((2 * d : ℕ) : ZMod p) + π.symm ((1 + 2 * i.val : ℕ) : ZMod p)) =
      if b i then ((2 * d + 2 + 2 * i.val : ℕ) : ZMod p)
      else ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p)
    rw [hfix_a, hfix_b, hsum]
    change swapFn ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p) = _
    have hu_val : ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p).val = 2 * d + 1 + 2 * i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hge : 2 * d + 1 ≤ 2 * d + 1 + 2 * i.val := by omega
    have hdiv : (2 * d + 1 + 2 * i.val - (2 * d + 1)) / 2 = i.val := by omega
    have hlt : (2 * d + 1 + 2 * i.val - (2 * d + 1)) / 2 < d := by rw [hdiv]; exact i.isLt
    have hmod : (2 * d + 1 + 2 * i.val - (2 * d + 1)) % 2 = 0 := by omega
    have hidx : (⟨(2 * d + 1 + 2 * i.val - (2 * d + 1)) / 2, hlt⟩ : Fin d) = i := Fin.ext hdiv
    dsimp only [swapFn]
    simp only [hu_val, hge, hlt, ↓reduceDIte, hidx]
    by_cases hbi : b i = true
    · simp only [hbi, hmod, ↓reduceIte]
      congr 1
      omega
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte]

/-- **Task-1 Sharp Adaptive-Adversary Online Lower Bound (`p - 3` mistakes):**
for EVERY deterministic online learner `L` on `ZMod p × ZMod p → ZMod p` (`p ≥ 4`), an adaptive
adversary querying `(1, y_0), …, (1, y_{p-4})` forces `p - 3` mistakes on a sequence realizable by
`relabelHypothesisClass p`. -/
theorem task1_adversarial_online_mistake_lower_bound (p : ℕ) [NeZero p] (hp : 4 ≤ p)
    (L : (t : ℕ) → (Fin t → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ∃ seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p,
      (∃ f ∈ relabelHypothesisClass p, ∀ t : Fin (p - 3), f (seq t).1 = (seq t).2) ∧
      onlineMistakeCount L seq = p - 3 := by
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    have h1 : (1 : ZMod p).val = 1 := by
      have : ((1 : ℕ) : ZMod p).val = 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      simpa using this
    rw [ZMod.val_zero, h1] at hv
    omega
  have hchain : ∀ k : ℕ, (hk : k ≤ p - 3) →
      ∃ vals : Fin (k + 2) → ZMod p,
        vals ⟨0, by omega⟩ = 0 ∧
        vals ⟨1, by omega⟩ = 1 ∧
        Function.Injective vals ∧
        ∀ t : Fin k,
          let seq_k : Fin k → (ZMod p × ZMod p) × ZMod p :=
            fun j => (((1 : ZMod p), vals ⟨j.val + 1, by omega⟩), vals ⟨j.val + 2, by omega⟩)
          L t.val (fun i : Fin t.val => seq_k ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq_k t).1 ≠
            (seq_k t).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      let vals0 : Fin 2 → ZMod p := fun i => if i.val = 0 then 0 else 1
      refine ⟨vals0, rfl, rfl, ?_, fun t => t.elim0⟩
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01
      · exact absurd hij.symm h01
      · rfl
    | succ m ih =>
      intro hm1
      obtain ⟨vals_m, h0, h1, hinj, hmis⟩ := ih (Nat.le_of_succ_le hm1)
      let seq_m : Fin m → (ZMod p × ZMod p) × ZMod p :=
        fun j => (((1 : ZMod p), vals_m ⟨j.val + 1, by omega⟩), vals_m ⟨j.val + 2, by omega⟩)
      let pred : ZMod p := L m seq_m (1, vals_m ⟨m + 1, by omega⟩)
      let forbidden : Finset (ZMod p) := (Finset.univ.image vals_m) ∪ {pred}
      have hforb_lt : forbidden.card < (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card]
        calc forbidden.card
            ≤ (Finset.univ.image vals_m).card + ({pred} : Finset (ZMod p)).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.univ : Finset (Fin (m + 2))).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = m + 3 := by rw [Finset.card_univ, Fintype.card_fin]
          _ < p := by omega
      obtain ⟨y_new, -, hy_notmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
      have hy_fresh : ∀ j : Fin (m + 2), vals_m j ≠ y_new := by
        intro j hEq
        exact hy_notmem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq⟩))
      have hy_ne_pred : pred ≠ y_new := by
        intro hEq
        exact hy_notmem (Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq.symm))
      let vals_s : Fin (m + 3) → ZMod p := fun i =>
        if hi : i.val < m + 2 then vals_m ⟨i.val, hi⟩ else y_new
      refine ⟨vals_s, ?_, ?_, ?_, ?_⟩
      · have hlt0 : 0 < m + 2 := by omega
        change (if hi : 0 < m + 2 then vals_m ⟨0, hi⟩ else y_new) = 0
        simp only [hlt0, ↓reduceDIte]
        exact h0
      · have hlt1 : 1 < m + 2 := by omega
        change (if hi : 1 < m + 2 then vals_m ⟨1, hi⟩ else y_new) = 1
        simp only [hlt1, ↓reduceDIte]
        exact h1
      · intro i j hij
        by_cases hi : i.val < m + 2 <;> by_cases hj : j.val < m + 2
        · simp only [vals_s, hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (Fin.mk.inj (hinj hij))
        · simp only [vals_s, hi, hj, ↓reduceDIte] at hij
          exact absurd hij (hy_fresh ⟨i.val, hi⟩)
        · simp only [vals_s, hi, hj, ↓reduceDIte] at hij
          exact absurd hij.symm (hy_fresh ⟨j.val, hj⟩)
        · exact Fin.ext (by omega)
      · intro t
        dsimp only
        by_cases ht : t.val < m
        · have hpref :
              (fun i : Fin t.val =>
                (((1 : ZMod p), vals_s ⟨i.val + 1, by omega⟩), vals_s ⟨i.val + 2, by omega⟩)) =
              (fun i : Fin t.val => seq_m ⟨i.val, lt_trans i.isLt ht⟩) := by
            funext i
            have hi1 : i.val + 1 < m + 2 := by omega
            have hi2 : i.val + 2 < m + 2 := by omega
            simp only [vals_s, seq_m, hi1, hi2, ↓reduceDIte]
          have ht1 : t.val + 1 < m + 2 := by omega
          have ht2 : t.val + 2 < m + 2 := by omega
          rw [hpref]
          simp only [vals_s, ht1, ht2, ↓reduceDIte]
          exact hmis ⟨t.val, ht⟩
        · have htm : t.val = m := by omega
          cases t with
          | mk tv htv =>
            dsimp only at htm
            subst tv
            have hpref :
                (fun i : Fin m =>
                  (((1 : ZMod p), vals_s ⟨i.val + 1, by omega⟩), vals_s ⟨i.val + 2, by omega⟩)) =
                seq_m := by
              funext i
              have hi1 : i.val + 1 < m + 2 := by omega
              have hi2 : i.val + 2 < m + 2 := by omega
              simp only [vals_s, seq_m, hi1, hi2, ↓reduceDIte]
            rw [hpref]
            have h1lt : m + 1 < m + 2 := by omega
            have h2nlt : ¬ (m + 2 < m + 2) := by omega
            simp only [vals_s, h1lt, h2nlt, ↓reduceDIte]
            exact hy_ne_pred
  obtain ⟨vals, _, h1, hinj, hmis⟩ := hchain (p - 3) le_rfl
  have hrem : (Finset.univ.image vals).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨y_last, -, hy_last⟩ := Finset.exists_mem_notMem_of_card_lt_card hrem
  let full : Fin p → ZMod p := fun i =>
    if hi : i.val < p - 3 + 2 then vals ⟨i.val, hi⟩ else y_last
  have hfull_inj : Function.Injective full := by
    intro i j hij
    by_cases hi : i.val < p - 3 + 2 <;> by_cases hj : j.val < p - 3 + 2
    · simp only [full, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (hinj hij))
    · simp only [full, hi, hj, ↓reduceDIte] at hij
      exact absurd (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩) hy_last
    · simp only [full, hi, hj, ↓reduceDIte] at hij
      exact absurd (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩) hy_last
    · exact Fin.ext (by omega)
  let π : Equiv.Perm (ZMod p) :=
    (Architectures.zmodEquivFin p).trans
      (Equiv.ofBijective full
        ((Fintype.bijective_iff_injective_and_card full).mpr
          ⟨hfull_inj, by rw [Fintype.card_fin, ZMod.card]⟩))
  let seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p :=
    fun j => (((1 : ZMod p), vals ⟨j.val + 1, by omega⟩), vals ⟨j.val + 2, by omega⟩)
  refine ⟨seq, ⟨relabelTarget π, ⟨π, rfl⟩, fun t => ?_⟩, ?_⟩
  · have hpi_apply : ∀ k : ℕ, (hk : k < p - 3 + 2) → π ((k : ℕ) : ZMod p) = vals ⟨k, hk⟩ := by
      intro k hk
      have hkp : k < p := by omega
      change full (Architectures.zmodEquivFin p ((k : ℕ) : ZMod p)) = vals ⟨k, hk⟩
      have hv : (Architectures.zmodEquivFin p ((k : ℕ) : ZMod p)).val = k := by
        simp [Architectures.zmodEquivFin, ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
      dsimp only [full]
      have hlt : (Architectures.zmodEquivFin p ((k : ℕ) : ZMod p)).val < p - 3 + 2 :=
        hv.symm ▸ hk
      simp only [hlt, ↓reduceDIte]
      congr 1
      exact Fin.ext hv
    have hpi1 : π 1 = 1 := by
      have h := hpi_apply 1 (by omega)
      rw [h1] at h
      simpa using h
    have hsym1 : π.symm 1 = 1 := by
      apply π.injective
      rw [π.apply_symm_apply, hpi1]
    have hsym_t1 : π.symm (vals ⟨t.val + 1, by omega⟩) = ((t.val + 1 : ℕ) : ZMod p) := by
      apply π.injective
      rw [π.apply_symm_apply, hpi_apply (t.val + 1) (by omega)]
    have hadd : (1 : ZMod p) + ((t.val + 1 : ℕ) : ZMod p) = ((t.val + 2 : ℕ) : ZMod p) := by
      push_cast; ring
    simp only [seq, relabelTarget, hsym1, hsym_t1, hadd]
    exact hpi_apply (t.val + 2) (by omega)
  · unfold onlineMistakeCount
    trans (Finset.univ : Finset (Fin (p - 3))).card
    · apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hmis t
    · rw [Finset.card_univ, Fintype.card_fin]

/-- **Minimax regret corollary on `Objects.AdvOnlineSetup` for Task 1:**
for every `p ≥ 4`, `Objects.Derived.minimaxRegret` at horizon `p - 3` is at least `p - 3`
(strictly beating the oblivious shattered-set bound `(p - 1) / 4` for every `p ≥ 4`). -/
theorem task1_advOnline_minimaxRegret_ge (p : ℕ) [NeZero p] (hp : 4 ≤ p) :
    ENNReal.ofReal ((p - 3 : ℕ) : ℝ) ≤
      minimaxRegret (realizableAdvOnlineSetup (task1HypothesisFinset p)) Set.univ (p - 3) := by
  unfold minimaxRegret
  refine le_iInf₂ fun L _ => ?_
  obtain ⟨seq, ⟨hstar, hhstarH, hhstar_fit⟩, hmis⟩ :=
    task1_adversarial_online_mistake_lower_bound p hp L
  have hhstarFin : hstar ∈ task1HypothesisFinset p := by
    simpa [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range] using hhstarH
  have hadm : seq ∈ (realizableAdvOnlineSetup (task1HypothesisFinset p)).admissibleSeqs (p - 3) :=
    ⟨hstar, hhstarFin, hhstar_fit⟩
  have hreg :
      seqRegret (realizableAdvOnlineSetup (task1HypothesisFinset p)) L (p - 3) seq hstar =
        ((p - 3 : ℕ) : ℝ) := by
    unfold seqRegret realizableAdvOnlineSetup
    dsimp only
    simp only [EReal.toReal_coe]
    have hcomp0 : ∑ t : Fin (p - 3),
        (if hstar (seq t).1 = (seq t).2 then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        simp [hhstar_fit t]
    have hcum :
        (∑ t : Fin (p - 3),
          (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
              (seq t).2 then (0 : ℝ) else 1)) = (onlineMistakeCount L seq : ℝ) := by
      unfold onlineMistakeCount
      have hpt : ∀ t : Fin (p - 3),
          (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
              (seq t).2 then (0 : ℝ) else 1) =
          (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
            (seq t).2 then (1 : ℝ) else 0) := by
        intro t
        by_cases h : L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2 <;> simp [h]
      simp_rw [hpt, Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert (show ((onlineMistakeCount L seq : ℝ) - 0) = ((p - 3 : ℕ) : ℝ) by
      rw [sub_zero, hmis]) using 2
    · convert hcum
    · convert hcomp0
  calc ENNReal.ofReal ((p - 3 : ℕ) : ℝ)
      = ENNReal.ofReal
          (seqRegret (realizableAdvOnlineSetup (task1HypothesisFinset p)) L (p - 3) seq hstar) := by
        rw [hreg]
    _ ≤ worstCaseRegret (realizableAdvOnlineSetup (task1HypothesisFinset p)) L (p - 3) := by
        unfold worstCaseRegret
        exact le_iSup₂_of_le seq hadm
          (le_iSup₂ (f := fun θ
            (_ : θ ∈ (realizableAdvOnlineSetup (task1HypothesisFinset p)).comparatorClass) =>
            ENNReal.ofReal
              (seqRegret (realizableAdvOnlineSetup (task1HypothesisFinset p)) L (p - 3) seq θ))
            hstar hhstarFin)

end OnlineAdversarialModArith

/-! ## Section 2: Block-Independent & `β`-Mixing Non-IID Bounds -/

section BlockMixingModArith

private theorem measure_le_add_tvDist_mod {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    μ s ≤ ν s + Metrics.tvDist μ ν := by
  have habs := abs_measure_real_sub_le_tvDist_toReal μ ν hs
  have hreal : (μ s).toReal ≤ (ν s).toReal + (Metrics.tvDist μ ν).toReal := by
    have h1 := (abs_le.mp habs).2
    linarith
  have h1 := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal (measure_ne_top μ s),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top ν s),
    ENNReal.ofReal_toReal (Metrics.tvDist_ne_top μ ν)] at h1
  exact h1

/-- **Task-1 Approximate `β`-Mixing PAC Bound:** under any `τ`-`β`-mixing law with marginal
`iidExampleLaw p π`, failure at risk `> ε` has probability at most
`(p! / φ(p)) * exp (-(n / τ) * ε) + β`. -/
theorem task1_betaMixing_pac_bound {p n τ : ℕ} [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    [IsFiniteMeasure S] {β : ℝ≥0∞}
    (hS : BetaMixing (iidExampleLaw p π) τ hτ β S) (ε : ℝ) :
    S {d | ∃ f ∈ relabelHypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelTarget π)} ≤
      ENNReal.ofReal
        ((((p.factorial / Nat.totient p : ℕ) : ℝ)) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p :=
    card_task1HypothesisFinset p
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ relabelHypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelTarget π)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ task1HypothesisFinset p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelTarget π x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ relabelHypothesisClass p ↔ f ∈ task1HypothesisFinset p := by
      simp [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range]
    have hfrac : ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        {x | f x ≠ relabelTarget π x}).toReal = disagreeFrac f (relabelTarget π) := by
      have htd := taskDist_uniformOn_eq_disagreeFrac f (relabelTarget π)
      unfold taskDist at htd
      rw [htd, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]
    rw [hmem, hfrac]
  rw [hEq, ← hcard]
  exact betaMixing_finite_class_zero_empRisk_bound
    (P_X := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelTask_deterministic π) hτ hS (task1HypothesisFinset p) ε

/-- **Task-1 Block-Independent PAC Bound:** exact `β = 0` specialization of
`task1_betaMixing_pac_bound`. -/
theorem task1_blockMixing_pac_bound {p n τ : ℕ} [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    (hS : BlockIndependent (iidExampleLaw p π) τ hτ S) (ε : ℝ) :
    S {d | ∃ f ∈ relabelHypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelTarget π)} ≤
      ENNReal.ofReal
        ((((p.factorial / Nat.totient p : ℕ) : ℝ)) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p :=
    card_task1HypothesisFinset p
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ relabelHypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelTarget π)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ task1HypothesisFinset p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelTarget π x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ relabelHypothesisClass p ↔ f ∈ task1HypothesisFinset p := by
      simp [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range]
    have hfrac : ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        {x | f x ≠ relabelTarget π x}).toReal = disagreeFrac f (relabelTarget π) := by
      have htd := taskDist_uniformOn_eq_disagreeFrac f (relabelTarget π)
      unfold taskDist at htd
      rw [htd, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]
    rw [hmem, hfrac]
  rw [hEq, ← hcard]
  exact blockMixing_finite_class_zero_empRisk_bound
    (P_X := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelTask_deterministic π) hτ hS (task1HypothesisFinset p) ε

/-- **Task-1 Sharp `Θ(τ * p log p)` Approximate `β`-Mixing Exact Recovery Bound:**
under any `τ`-`β`-mixing law with marginal `iidExampleLaw p π`, exact recovery holds outside
probability at most `δ + β` whenever `8 * p * log (4 * p / δ) ≤ n / τ`. -/
theorem task1_betaMixing_exact_recovery_bound {p n τ : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hτ : 1 ≤ τ) (π : Equiv.Perm (ZMod p))
    {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n} [IsFiniteMeasure S] {β : ℝ≥0∞}
    (hS : BetaMixing (iidExampleLaw p π) τ hτ β S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧
        ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ + β := by
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) :=
    (task1HypothesisFinset p).filter (fun f => f ≠ relabelTarget π)
  let Esub : Set (Fin (n / τ) → (ZMod p × ZMod p) × ZMod p) :=
    ⋃ f ∈ Hwrong, {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2}
  have hEsub_meas : MeasurableSet Esub := (Set.toFinite Esub).measurableSet
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i : Fin n, f (d i).1 = (d i).2} ⊆
        blockSubsample n τ hτ ⁻¹' Esub := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
      ⟨by simpa [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range] using hfH, hfne⟩
    exact Set.mem_biUnion hfmem (fun j => hfit (blockSubsampleIdx hτ j))
  have hfin_map : IsFiniteMeasure (S.map (blockSubsample n τ hτ)) :=
    Measure.isFiniteMeasure_map S (blockSubsample n τ hτ)
  calc S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧
            ∀ i : Fin n, f (d i).1 = (d i).2}
      ≤ S (blockSubsample n τ hτ ⁻¹' Esub) := measure_mono hsub
    _ = (S.map (blockSubsample n τ hτ)) Esub :=
        (Measure.map_apply (measurable_blockSubsample n τ hτ) hEsub_meas).symm
    _ ≤ iidDatasetLaw p π (n / τ) Esub +
          Metrics.tvDist (S.map (blockSubsample n τ hτ)) (iidDatasetLaw p π (n / τ)) :=
        measure_le_add_tvDist_mod _ _ hEsub_meas
    _ ≤ (∑ f ∈ Hwrong, iidDatasetLaw p π (n / τ)
          {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2}) + β :=
        add_le_add (measure_biUnion_finset_le _ _) hS
    _ ≤ (∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) *
          disagreeFrac f (relabelTarget π)))) + β :=
        add_le_add (Finset.sum_le_sum fun f _ => iid_zero_empErr_le_exp π (n / τ) f) le_rfl
    _ ≤ ENNReal.ofReal δ + β :=
        add_le_add (stratified_exp_sum_le hp π hδ0 hδ1 hsample) le_rfl

/-- **Task-1 Sharp `Θ(τ * p log p)` Block-Independent Exact Recovery Bound:**
under any `τ`-block-independent law with marginal `iidExampleLaw p π`, exact recovery holds with
probability at least `1 - δ` whenever `8 * p * log (4 * p / δ) ≤ n / τ`. -/
theorem task1_blockMixing_exact_recovery_bound {p n τ : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hτ : 1 ≤ τ) (π : Equiv.Perm (ZMod p))
    {S : BatchSampling (ZMod p × ZMod p) (ZMod p) n}
    (hS : BlockIndependent (iidExampleLaw p π) τ hτ S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧
        ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ := by
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) :=
    (task1HypothesisFinset p).filter (fun f => f ≠ relabelTarget π)
  let Esub : Set (Fin (n / τ) → (ZMod p × ZMod p) × ZMod p) :=
    ⋃ f ∈ Hwrong, {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2}
  have hEsub_meas : MeasurableSet Esub := (Set.toFinite Esub).measurableSet
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i : Fin n, f (d i).1 = (d i).2} ⊆
        blockSubsample n τ hτ ⁻¹' Esub := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
      ⟨by simpa [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range] using hfH, hfne⟩
    exact Set.mem_biUnion hfmem (fun j => hfit (blockSubsampleIdx hτ j))
  calc S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧
            ∀ i : Fin n, f (d i).1 = (d i).2}
      ≤ S (blockSubsample n τ hτ ⁻¹' Esub) := measure_mono hsub
    _ = (S.map (blockSubsample n τ hτ)) Esub :=
        (Measure.map_apply (measurable_blockSubsample n τ hτ) hEsub_meas).symm
    _ = iidDatasetLaw p π (n / τ) Esub := by rw [hS]; rfl
    _ ≤ ∑ f ∈ Hwrong, iidDatasetLaw p π (n / τ)
          {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) *
          disagreeFrac f (relabelTarget π))) :=
        Finset.sum_le_sum fun f _ => iid_zero_empErr_le_exp π (n / τ) f
    _ ≤ ENNReal.ofReal δ :=
        stratified_exp_sum_le hp π hδ0 hδ1 hsample

/-- **Task-2 Approximate `β`-Mixing PAC Bound:** for primes `q < p` and any `τ`-`β`-mixing law with
marginal `foldedIidExampleLaw p q π_in π_out`, failure at risk `> ε` has probability at most
`((p! * q!) / 2) * exp (-(n / τ) * ε) + β`. -/
theorem task2_betaMixing_pac_bound {p q n τ : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {S : BatchSampling (ZMod p × ZMod p) (ZMod q) n} [IsFiniteMeasure S] {β : ℝ≥0∞}
    (hS : BetaMixing (foldedIidExampleLaw p q π_in π_out) τ hτ β S) (ε : ℝ) :
    S {d | ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((p.factorial * q.factorial) / 2 : ℕ) : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β := by
  have hcard : (foldedHypothesisFinset p q).card = (p.factorial * q.factorial) / 2 :=
    card_foldedHypothesisFinset_prime hp hq hqp
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ foldedHypothesisFinset p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelFoldedTarget π_in π_out x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ foldedHypothesisClass p q ↔ f ∈ foldedHypothesisFinset p q :=
      (mem_foldedHypothesisFinset f).symm
    have hfrac : ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        {x | f x ≠ relabelFoldedTarget π_in π_out x}).toReal =
        disagreeFrac f (relabelFoldedTarget π_in π_out) := by
      have htd := taskDist_uniformOn_eq_disagreeFrac f (relabelFoldedTarget π_in π_out)
      unfold taskDist at htd
      rw [htd, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]
    rw [hmem, hfrac]
  rw [hEq, ← hcard]
  exact betaMixing_finite_class_zero_empRisk_bound
    (P_X := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelFoldedTask_deterministic π_in π_out) hτ hS (foldedHypothesisFinset p q) ε

/-- **Task-2 Block-Independent PAC Bound:** for primes `q < p` and any `τ`-block-independent law
with marginal `foldedIidExampleLaw p q π_in π_out`, failure at risk `> ε` has probability at most
`((p! * q!) / 2) * exp (-(n / τ) * ε)`. -/
theorem task2_blockMixing_pac_bound {p q n τ : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {S : BatchSampling (ZMod p × ZMod p) (ZMod q) n}
    (hS : BlockIndependent (foldedIidExampleLaw p q π_in π_out) τ hτ S)
    (ε : ℝ) :
    S {d | ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((p.factorial * q.factorial) / 2 : ℕ) : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  have hcard : (foldedHypothesisFinset p q).card = (p.factorial * q.factorial) / 2 :=
    card_foldedHypothesisFinset_prime hp hq hqp
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ foldedHypothesisFinset p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelFoldedTarget π_in π_out x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ foldedHypothesisClass p q ↔ f ∈ foldedHypothesisFinset p q :=
      (mem_foldedHypothesisFinset f).symm
    have hfrac : ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        {x | f x ≠ relabelFoldedTarget π_in π_out x}).toReal =
        disagreeFrac f (relabelFoldedTarget π_in π_out) := by
      have htd := taskDist_uniformOn_eq_disagreeFrac f (relabelFoldedTarget π_in π_out)
      unfold taskDist at htd
      rw [htd, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]
    rw [hmem, hfrac]
  rw [hEq, ← hcard]
  exact blockMixing_finite_class_zero_empRisk_bound
    (P_X := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelFoldedTask_deterministic π_in π_out) hτ hS (foldedHypothesisFinset p q) ε

end BlockMixingModArith

/-! ## Section 3: Asymptotic `Filter.Tendsto` Scaling Laws on `Objects.FamilySetup ℕ` -/

section ScalingLaws

/-- Canonical `WithoutReplacement` dataset law for Task 1 at modulus `p`, permutation `π`, and
sample size `n`. -/
def task1WoRLaw (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    BatchSampling (ZMod p × ZMod p) (ZMod p) n :=
  (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}).bind
    (Sampling.labelled (relabelTask π))

theorem task1WoRLaw_withoutReplacement (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    Sampling.WithoutReplacement (relabelTask π) (task1WoRLaw p π n) :=
  rfl

/-- Worst-case `WithoutReplacement` ambiguity / failure probability across all relabellings
`π ∈ Equiv.Perm (ZMod p)` at modulus `p` and sample size `n`. -/
def task1WoRFailureProb (p n : ℕ) : ℝ≥0∞ :=
  if hp : 2 ≤ p then
    letI : NeZero p := ⟨by omega⟩
    ⨆ π : Equiv.Perm (ZMod p),
      task1WoRLaw p π n
        {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
  else 0

/-- Exact algorithm-independent minimax exact-recovery error probability under `WithoutReplacement`
at modulus `p` and sample size `n`. -/
def task1WoRMinimaxErr (p n : ℕ) : ℝ≥0∞ :=
  if hp : 2 ≤ p then
    letI : NeZero p := ⟨by omega⟩
    ⨅ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
      ⨆ π : Equiv.Perm (ZMod p),
        task1WoRLaw p π n {d | A d ≠ relabelTarget π}
  else 0

/-- Realizable-consistent ERM witnesses that minimax exact-recovery error is always bounded above
by the ambiguity probability `task1WoRFailureProb`. -/
theorem task1WoRMinimaxErr_le_failureProb (p n : ℕ) :
    task1WoRMinimaxErr p n ≤ task1WoRFailureProb p n := by
  unfold task1WoRMinimaxErr task1WoRFailureProb
  split_ifs with hp
  · have : NeZero p := ⟨by omega⟩
    let erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p) := fun d =>
      if h : ∃ f ∈ relabelHypothesisClass p, ∀ i, f (d i).1 = (d i).2 then h.choose else relabelTarget 1
    refine iInf_le_of_le erm (iSup_mono fun π => ?_)
    have hfull : task1WoRLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = 0 := by
      rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π)
            (task1WoRLaw_withoutReplacement p π n),
          Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
      have hempty : (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
          {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = ∅ := by
        ext x; simp
      rw [hempty, measure_empty]
    have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ⊆
        {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
      rintro d ⟨hreal, hne⟩
      have hex : ∃ f ∈ relabelHypothesisClass p, ∀ i, f (d i).1 = (d i).2 :=
        ⟨relabelTarget π, ⟨π, rfl⟩, fun i => (hreal i).symm⟩
      have herm_eq : erm d = hex.choose := by simp only [erm, hex, ↓reduceDIte]
      exact ⟨erm d, herm_eq ▸ hex.choose_spec.1, hne, herm_eq ▸ hex.choose_spec.2⟩
    have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod p | erm d ≠ relabelTarget π} ⊆
        {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ∪
          {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := by
      intro d hd
      by_cases hr : ∀ i, (d i).2 = relabelTarget π (d i).1
      · exact Or.inl ⟨hr, hd⟩
      · exact Or.inr hr
    calc task1WoRLaw p π n {d | erm d ≠ relabelTarget π}
        ≤ task1WoRLaw p π n ({d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧
              erm d ≠ relabelTarget π} ∪
            {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1}) := measure_mono hcov
      _ ≤ task1WoRLaw p π n {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧
              erm d ≠ relabelTarget π} +
            task1WoRLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} :=
          measure_union_le _ _
      _ = task1WoRLaw p π n {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧
              erm d ≠ relabelTarget π} := by rw [hfull, add_zero]
      _ ≤ task1WoRLaw p π n
            {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
          measure_mono hsub
  · exact le_rfl

/-- **Theorem 3A (Supercritical Asymptotic Scaling Law — `Filter.Tendsto` to `0`):**
along `Filter.atTop` as `p → ∞`, for ANY supercritical sample schedule `n : ℕ → ℕ` eventually
satisfying `8 * p * log (4 * p * p) ≤ n p ≤ p²`, BOTH `task1WoRFailureProb p (n p)` and
`task1WoRMinimaxErr p (n p)` tend to `0` in `ℝ≥0∞`. -/
theorem task1_scaling_law_supercritical_tendsto_zero (n : ℕ → ℕ)
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n p : ℝ) ∧ n p ≤ p * p) :
    Filter.Tendsto (fun p => task1WoRFailureProb p (n p)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (n p)) Filter.atTop (nhds 0) := by
  have hle_ev : ∀ᶠ p : ℕ in Filter.atTop,
      task1WoRFailureProb p (n p) ≤ ENNReal.ofReal (1 / (p : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hsuper] with p hp ⟨hsample, hnp2⟩
    have : NeZero p := ⟨by omega⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hδ0 : (0 : ℝ) < 1 / (p : ℝ) := div_pos one_pos hp_pos
    have hδ1 : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      exact_mod_cast (show 1 ≤ p by omega)
    have harg : 4 * (p : ℝ) / (1 / (p : ℝ)) = 4 * (p : ℝ) * (p : ℝ) := by
      field_simp [hp_pos.ne']
    have hsample' : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / (1 / (p : ℝ))) ≤ (n p : ℝ) := by
      rwa [harg]
    unfold task1WoRFailureProb
    simp only [hp, ↓reduceDIte]
    refine iSup_le fun π => ?_
    exact distance_stratified_recovery_bound hp π hnp2 hδ0 hδ1
      (task1WoRLaw_withoutReplacement p π (n p)) hsample'
  have hupper_tendsto :
      Filter.Tendsto (fun p : ℕ => ENNReal.ofReal (1 / (p : ℝ))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun p : ℕ => (1 : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hcont : Filter.Tendsto ENNReal.ofReal (nhds (0 : ℝ)) (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto
    rw [ENNReal.ofReal_zero] at hcont
    exact hcont.comp h0
  have hfail : Filter.Tendsto (fun p => task1WoRFailureProb p (n p)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
      (Filter.Eventually.of_forall fun _ => zero_le) hle_ev
  have hminimax : Filter.Tendsto (fun p => task1WoRMinimaxErr p (n p)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfail
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun p => task1WoRMinimaxErr_le_failureProb p (n p))
  exact ⟨hfail, hminimax⟩

/-- Prime-filter specialization of Theorem 3A: along primes `p → ∞`, supercritical failure
probability tends to `0`. -/
theorem task1_scaling_law_supercritical_primes_tendsto_zero (n : ℕ → ℕ)
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n p : ℝ) ∧ n p ≤ p * p) :
    Filter.Tendsto (fun p => task1WoRFailureProb p (n p))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) (nhds 0) :=
  (task1_scaling_law_supercritical_tendsto_zero n hsuper).1.mono_left inf_le_left

/-- **Theorem 3B (Subcritical Asymptotic Lower Bound):**
along `Filter.atTop`, for ANY subcritical sample schedule `n : ℕ → ℕ` eventually satisfying
`n p ≤ (p / 24) * log (p - 1)`, `task1WoRMinimaxErr p (n p)` stays eventually `≥ 1 / 4` and
cannot tend to `0`. -/
theorem task1_scaling_law_subcritical_lower_bound (n : ℕ → ℕ)
    (hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ)) :
    (∀ᶠ p : ℕ in Filter.atTop, ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n p)) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ p : ℕ in Filter.atTop,
      ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n p) := by
    filter_upwards [Filter.eventually_ge_atTop 17, hsub] with p hp17 hnp
    have hp2 : 2 ≤ p := by omega
    have : NeZero p := ⟨by omega⟩
    unfold task1WoRMinimaxErr
    simp only [hp2, ↓reduceDIte]
    refine le_iInf fun A => ?_
    exact withoutReplacement_minimax_exact_recovery_lower_bound hp17 hnp
      (fun π => task1WoRLaw p π (n p))
      (fun π => task1WoRLaw_withoutReplacement p π (n p)) A
  refine ⟨hev, fun htend => ?_⟩
  have hle0 : ENNReal.ofReal (1 / 4) ≤ 0 := ge_of_tendsto htend hev
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hle0 hpos

/-- Class-risk curve `i ↦ ennClassRisk (F.setupAt i)` of any index-dependent `FamilySetup ι`. -/
def familyClassRiskCurve {ι : Type*} (F : FamilySetup ι) (i : ι) : ℝ≥0∞ :=
  letI := F.instMeasIn i
  letI := F.instMeasLabel i
  letI := F.instZeroTime i
  letI := F.instMeasState i
  letI := F.instMeasData i
  ennClassRisk (F.setupAt i)

/-- **Native Index-Dependent `Objects.FamilySetup ℕ` (`S2-GAP-1`)** for the `p → ∞` modular
addition scaling family with native spaces `inSpace p := ZMod (max p 1) × ZMod (max p 1)` and
`labelSpace p = outSpace p = ZMod (max p 1)` (eliminating the legacy `ℕ`-embedding). -/
def task1FamilySetup (n : ℕ → ℕ)
    (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1))) : FamilySetup ℕ where
  indexFilter := Filter.atTop
  inSpace p := ZMod (max p 1) × ZMod (max p 1)
  labelSpace p := ZMod (max p 1)
  outSpace p := ZMod (max p 1)
  paramSpace p := Equiv.Perm (ZMod (max p 1))
  stateSpace p := Equiv.Perm (ZMod (max p 1))
  timeDomain _ := ℕ
  dataSpace p := Fin (n p) → (ZMod (max p 1) × ZMod (max p 1)) × ZMod (max p 1)
  instMeasIn _ := inferInstance
  instMeasLabel _ := inferInstance
  instZeroTime _ := inferInstance
  instMeasState _ := ⊤
  instMeasData _ := inferInstance
  setupAt p :=
    letI : NeZero (max p 1) := ⟨by omega⟩
    letI : MeasurableSpace (Equiv.Perm (ZMod (max p 1))) := ⊤
    { world :=
        { population := uniformOn (Set.univ : Set (ZMod (max p 1) × ZMod (max p 1)))
          task := relabelTask (πs p) }
      sampling := task1WoRLaw (max p 1) (πs p) (n p)
      model := fun π x => relabelTarget π x
      algorithm :=
        { init := Measure.dirac (πs p)
          stateLaw := fun _ _ => Measure.dirac (πs p)
          stateLaw_zero := fun _ => rfl
          params := id }
      loss := (LossAtom.zeroOne (ZMod (max p 1))).evalEReal }

/-- **Theorem 3C (`FamilySetup` Sharp Phase Transition):**
the native `task1FamilySetup` family has identically zero realizable `familyClassRiskCurve`
(tending to `0` along `indexFilter = Filter.atTop`), while exact recovery undergoes a sharp
`n / (p log p)` phase transition: `task1WoRMinimaxErr → 0` above `8 * p * log (4 * p²)` and stays
eventually `≥ 1 / 4` below `(p / 24) * log (p - 1)`. -/
theorem task1_familySetup_phase_transition (n_sup n_sub : ℕ → ℕ)
    (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1)))
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n_sup p : ℝ) ∧ n_sup p ≤ p * p)
    (hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n_sub p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ)) :
    Filter.Tendsto (familyClassRiskCurve (task1FamilySetup n_sup πs))
        (task1FamilySetup n_sup πs).indexFilter (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sup p))
        (task1FamilySetup n_sup πs).indexFilter (nhds 0) ∧
      (∀ᶠ p : ℕ in (task1FamilySetup n_sub πs).indexFilter,
        ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n_sub p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sub p))
        (task1FamilySetup n_sub πs).indexFilter (nhds 0) := by
  have hcurve0 : ∀ p : ℕ, familyClassRiskCurve (task1FamilySetup n_sup πs) p = 0 := by
    intro p
    refine le_antisymm ?_ zero_le
    unfold familyClassRiskCurve task1FamilySetup
    dsimp only
    have : NeZero (max p 1) := ⟨by omega⟩
    let _ : MeasurableSpace (Equiv.Perm (ZMod (max p 1))) := ⊤
    refine (ennClassRisk_le_ennRisk _ (πs p)).trans_eq ?_
    unfold ennRisk dataLaw World.dataLaw
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod (max p 1) × ZMod (max p 1),
        ∫⁻ y, ((LossAtom.zeroOne (ZMod (max p 1))).evalEReal
            (relabelTarget (πs p) x) y).toENNReal
          ∂relabelTask (πs p) x = 0 := by
      intro x
      rw [relabelTask_deterministic (πs p) x, lintegral_dirac' _ (measurable_of_countable _)]
      simp [LossAtom.evalEReal]
    simp_rw [pointLossENN, pointLoss, hinner]
    simp
  have hclass_tend : Filter.Tendsto (familyClassRiskCurve (task1FamilySetup n_sup πs))
      (task1FamilySetup n_sup πs).indexFilter (nhds 0) := by
    have hfun : familyClassRiskCurve (task1FamilySetup n_sup πs) = fun _ => 0 := funext hcurve0
    rw [hfun]
    exact tendsto_const_nhds
  exact ⟨hclass_tend,
    (task1_scaling_law_supercritical_tendsto_zero n_sup hsuper).2,
    (task1_scaling_law_subcritical_lower_bound n_sub hsub).1,
    (task1_scaling_law_subcritical_lower_bound n_sub hsub).2⟩

end ScalingLaws

/-! ## Section 4: Transfer Learning & Low-Rank / Head Adaptation (`Objects.AdaptSetup`) -/

section TransferAdaptation

/-- Hypothesis class for Task-2 head adaptation on top of a **gauge-fixed pretrained Stage-1
backbone supplying exact `π_in`**: only the output head permutation `π_out ∈ Equiv.Perm (ZMod q)`
is unknown. -/
def transferHypothesisClass (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) : Set (ZMod p × ZMod p → ZMod q) :=
  Set.range (fun π_out : Equiv.Perm (ZMod q) => relabelFoldedTarget π_in π_out)

/-- Finite `Finset` form of `transferHypothesisClass p q π_in`. -/
def transferHypothesisFinset (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) : Finset (ZMod p × ZMod p → ZMod q) :=
  Finset.univ.image (fun π_out : Equiv.Perm (ZMod q) => relabelFoldedTarget π_in π_out)

theorem mem_transferHypothesisFinset {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod q) :
    f ∈ transferHypothesisFinset p q π_in ↔ f ∈ transferHypothesisClass p q π_in := by
  simp [transferHypothesisFinset, transferHypothesisClass, Set.mem_range]

/-- Whenever `q ≤ p`, the map `π_out ↦ relabelFoldedTarget π_in π_out` is injective: knowing
`π_in` makes `π_out` uniquely identifiable from the folded table. -/
theorem relabelFoldedTarget_injective_out {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) :
    Function.Injective (fun π_out : Equiv.Perm (ZMod q) => relabelFoldedTarget π_in π_out) := by
  intro π_out₁ π_out₂ hEq
  ext y
  obtain ⟨s, hs⟩ := foldMod_surjective_of_le p q hqp y
  have hx := congrFun hEq (π_in s, π_in 0)
  simp only [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_apply_apply,
    add_zero, hs] at hx
  exact hx

/-- **Theorem 4A (Adapted Hypothesis Class Cardinality & Compression Factor `p! / 2`):**
1. For any `q ≤ p`, `Nat.card (transferHypothesisClass p q π_in) = q.factorial`.
2. For primes `q < p`,
   `Nat.card (foldedHypothesisClass p q) = (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in)`
   and `Nat.card (transferHypothesisClass p q π_in) < Nat.card (foldedHypothesisClass p q)`. -/
theorem transfer_task1_to_task2_hypothesis_card {p q : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) :
    Nat.card (transferHypothesisClass p q π_in) = q.factorial ∧
      (transferHypothesisFinset p q π_in).card = q.factorial ∧
      (Nat.Prime p → Nat.Prime q → q < p →
        Nat.card (foldedHypothesisClass p q) =
          (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in) ∧
        Nat.card (transferHypothesisClass p q π_in) < Nat.card (foldedHypothesisClass p q)) := by
  have hfin : (transferHypothesisFinset p q π_in).card = q.factorial := by
    unfold transferHypothesisFinset
    rw [Finset.card_image_of_injective _ (relabelFoldedTarget_injective_out hqp π_in),
      Finset.card_univ, Fintype.card_perm, ZMod.card]
  have hnat : Nat.card (transferHypothesisClass p q π_in) = q.factorial := by
    have himg : (transferHypothesisFinset p q π_in).card =
        Nat.card (transferHypothesisClass p q π_in) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext f; simpa using mem_transferHypothesisFinset π_in f
    rw [← himg, hfin]
  refine ⟨hnat, hfin, fun hp hq hqlt => ?_⟩
  have h2p : 2 ≤ p := hp.two_le
  have h3p : 3 ≤ p := by have := hq.two_le; omega
  have hdvd : 2 ∣ p.factorial := by
    have h := Nat.factorial_dvd_factorial h2p
    simpa using h
  have hmul : Nat.card (foldedHypothesisClass p q) =
      (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in) := by
    rw [card_foldedHypothesisClass_prime p q hp hq hqlt, hnat, Nat.div_mul_right_comm hdvd]
  have hgt1 : 1 < p.factorial / 2 := by
    have h6 : 6 ≤ p.factorial := by
      change (3).factorial ≤ p.factorial
      exact Nat.factorial_le h3p
    omega
  have hlt : Nat.card (transferHypothesisClass p q π_in) <
      Nat.card (foldedHypothesisClass p q) := by
    rw [hmul]
    have hqpos : 0 < Nat.card (transferHypothesisClass p q π_in) := by
      rw [hnat]; exact Nat.factorial_pos q
    calc Nat.card (transferHypothesisClass p q π_in)
        = 1 * Nat.card (transferHypothesisClass p q π_in) := (one_mul _).symm
      _ < (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in) :=
          Nat.mul_lt_mul_of_pos_right hgt1 hqpos
  exact ⟨hmul, hlt⟩

/-- Total fiber cardinality over `ZMod p × ZMod p` for `relabelFoldedTarget π_in π_out`, summed
directly from `FoldedModAdd.card_relabelFoldedTarget_row_fiber`. -/
theorem card_relabelFoldedTarget_total_fiber (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (y : ZMod q) :
    (Finset.univ.filter (fun x : ZMod p × ZMod p => relabelFoldedTarget π_in π_out x = y)).card =
      p * (p / q + if (π_out.symm y).val < p % q then 1 else 0) := by
  have hcard_eq :
      (Finset.univ.filter (fun x : ZMod p × ZMod p => relabelFoldedTarget π_in π_out x = y)).card =
        ∑ a : ZMod p,
          (Finset.univ.filter (fun b : ZMod p => relabelFoldedTarget π_in π_out (a, b) = y)).card := by
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  rw [hcard_eq]
  simp_rw [card_relabelFoldedTarget_row_fiber p q π_in π_out _ y, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul]

/-- Any two distinct permutations of `ZMod q` disagree on at least two distinct outputs `y₁ ≠ y₂`. -/
private theorem exists_two_disagree_of_perm_ne {α : Type*} {σ₁ σ₂ : Equiv.Perm α} (hne : σ₁ ≠ σ₂) :
    ∃ y₁ y₂ : α, y₁ ≠ y₂ ∧ σ₁ y₁ ≠ σ₂ y₁ ∧ σ₁ y₂ ≠ σ₂ y₂ := by
  have hex : ∃ y₁ : α, σ₁ y₁ ≠ σ₂ y₁ := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨y₁, hy₁⟩ := hex
  let y₂ : α := σ₂.symm (σ₁ y₁)
  have hy21 : y₁ ≠ y₂ := by
    intro heq
    apply hy₁
    have h2 : σ₂ y₂ = σ₁ y₁ := σ₂.apply_symm_apply (σ₁ y₁)
    rw [← heq] at h2
    exact h2.symm
  have hy₂ : σ₁ y₂ ≠ σ₂ y₂ := by
    intro heq
    have h2 : σ₂ y₂ = σ₁ y₁ := σ₂.apply_symm_apply (σ₁ y₁)
    rw [h2] at heq
    exact hy21 (σ₁.injective heq).symm
  exact ⟨y₁, y₂, hy21, hy₁, hy₂⟩

/-- **Exact Transfer Disagreement Count Lower Bound:** for any `π_out₁ ≠ π_out₂`, the two adapted
Task-2 targets disagree on at least `2 * p * (p / q)` input pairs in `ZMod p × ZMod p`. -/
theorem transfer_disagreeCount_ge {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) {π_out₁ π_out₂ : Equiv.Perm (ZMod q)} (hne : π_out₁ ≠ π_out₂) :
    2 * p * (p / q) ≤
      disagreeCount (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) := by
  obtain ⟨y₁, y₂, hy12, hne₁, hne₂⟩ := exists_two_disagree_of_perm_ne hne
  let F₁ : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun x => relabelFoldedTarget π_in 1 x = y₁)
  let F₂ : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun x => relabelFoldedTarget π_in 1 x = y₂)
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hy12 (h1.symm.trans h2)
  have hsub : F₁ ∪ F₂ ⊆
      disagreeSet (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) := by
    intro x hx
    simp only [disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_union] at hx
    rcases hx with hx₁ | hx₂
    · have hy : foldedTarget p q (π_in.symm x.1, π_in.symm x.2) = y₁ :=
        (Finset.mem_filter.mp hx₁).2
      simpa [relabelFoldedTarget, hy] using hne₁
    · have hy : foldedTarget p q (π_in.symm x.1, π_in.symm x.2) = y₂ :=
        (Finset.mem_filter.mp hx₂).2
      simpa [relabelFoldedTarget, hy] using hne₂
  have hF₁ : p * (p / q) ≤ F₁.card := by
    have h := card_relabelFoldedTarget_total_fiber p q π_in 1 y₁
    change F₁.card = p * (p / q + if ((1 : Equiv.Perm (ZMod q)).symm y₁).val < p % q then 1 else 0)
      at h
    rw [h]
    exact Nat.mul_le_mul_left p (Nat.le_add_right _ _)
  have hF₂ : p * (p / q) ≤ F₂.card := by
    have h := card_relabelFoldedTarget_total_fiber p q π_in 1 y₂
    change F₂.card = p * (p / q + if ((1 : Equiv.Perm (ZMod q)).symm y₂).val < p % q then 1 else 0)
      at h
    rw [h]
    exact Nat.mul_le_mul_left p (Nat.le_add_right _ _)
  calc 2 * p * (p / q)
      = p * (p / q) + p * (p / q) := by ring
    _ ≤ F₁.card + F₂.card := Nat.add_le_add hF₁ hF₂
    _ = (F₁ ∪ F₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ disagreeCount (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) :=
        Finset.card_le_card hsub

/-- **Uniform `p`-Independent Transfer Disagreement Fraction (`≥ 1 / q`):**
for EVERY `q ≤ p` and distinct output heads `π_out₁ ≠ π_out₂`,
`1 / (q : ℝ) ≤ disagreeFrac (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂)`. -/
theorem transfer_disagreeFrac_ge {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) {π_out₁ π_out₂ : Equiv.Perm (ZMod q)} (hne : π_out₁ ≠ π_out₂) :
    1 / (q : ℝ) ≤
      disagreeFrac (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiv_ge1 : 1 ≤ p / q := (Nat.le_div_iff_mul_le (NeZero.pos q)).mpr (by simpa using hqp)
  have hnat_bound : p ≤ 2 * (p / q) * q := by
    have hdm : q * (p / q) + p % q = p := Nat.div_add_mod p q
    have hrem : p % q < q := Nat.mod_lt p (NeZero.pos q)
    have h1 : q * (p / q) + q ≤ 2 * (p / q) * q := by
      have : 1 * q ≤ (p / q) * q := Nat.mul_le_mul_right q hdiv_ge1
      linarith
    omega
  have hcnt_ge : p * p ≤ q * disagreeCount (relabelFoldedTarget π_in π_out₁)
      (relabelFoldedTarget π_in π_out₂) := by
    calc p * p ≤ p * (2 * (p / q) * q) := Nat.mul_le_mul_left p hnat_bound
      _ = q * (2 * p * (p / q)) := by ring
      _ ≤ q * disagreeCount (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) :=
          Nat.mul_le_mul_left q (transfer_disagreeCount_ge π_in hne)
  unfold disagreeFrac
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul,
    div_le_div_iff₀ hq_pos (mul_pos hp_pos hp_pos), one_mul]
  have hcntR : (p : ℝ) * (p : ℝ) ≤
      (q : ℝ) * (disagreeCount (relabelFoldedTarget π_in π_out₁)
        (relabelFoldedTarget π_in π_out₂) : ℝ) := by
    exact_mod_cast hcnt_ge
  linarith

private theorem mul_log_factorial_le_sq_log {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (m : ℝ) * Real.log ((m.factorial : ℝ) / δ) ≤
      (m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast factorial_le_pow_nat m
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlog_fac : Real.log ((m.factorial : ℝ) / δ) ≤ (m : ℝ) * Real.log ((m : ℝ) / δ) := by
    calc Real.log ((m.factorial : ℝ) / δ)
        ≤ Real.log ((m : ℝ) ^ m / δ) :=
          Real.log_le_log (div_pos hfac_pos hδ0) (div_le_div_of_nonneg_right hfac_le hδ0.le)
      _ = Real.log ((m : ℝ) ^ m) + Real.log (1 / δ) := by
          rw [← Real.log_mul (pow_pos hm_pos m).ne' (div_pos one_pos hδ0).ne']
          congr 1; field_simp [hδ0.ne']
      _ = (m : ℝ) * Real.log (m : ℝ) + Real.log (1 / δ) := by rw [Real.log_pow]
      _ ≤ (m : ℝ) * Real.log (m : ℝ) + (m : ℝ) * Real.log (1 / δ) := by nlinarith
      _ = (m : ℝ) * (Real.log (m : ℝ) + Real.log (1 / δ)) := by ring
      _ = (m : ℝ) * Real.log ((m : ℝ) / δ) := by
          rw [← Real.log_mul hm_pos.ne' (div_pos one_pos hδ0).ne']
          congr 2; field_simp [hδ0.ne']
  calc (m : ℝ) * Real.log ((m.factorial : ℝ) / δ)
      ≤ (m : ℝ) * ((m : ℝ) * Real.log ((m : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left hlog_fac hm_pos.le
    _ = (m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ) := by ring

/-- **Theorem 4B (`p`-Independent Transfer Learning Exact-Recovery Sample Complexity):**
adapting ONLY the Stage-2 output head on top of a frozen pretrained Task-1 backbone `π_in` achieves
exact recovery with probability at least `1 - δ` under BOTH `Sampling.WithoutReplacement` AND
`Sampling.IID` at `n ≥ q * log (q! / δ)` (completely independent of `p`). -/
theorem transfer_task1_to_task2_sample_complexity {p q n : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hsample : (q : ℝ) * Real.log ((q.factorial : ℝ) / δ) ≤ (n : ℝ)) :
    (∀ S : BatchSampling (ZMod p × ZMod p) (ZMod q) n,
      n ≤ p * p →
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
      S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ) ∧
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hp_pos : 0 < p := NeZero.pos p
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by rw [hXcard]; exact Nat.mul_pos hp_pos hp_pos
  let Hwrong : Finset (ZMod p × ZMod p → ZMod q) :=
    (transferHypothesisFinset p q π_in).filter (fun f => f ≠ relabelFoldedTarget π_in π_out)
  have hHwrong_card : Hwrong.card ≤ q.factorial := by
    calc Hwrong.card ≤ (transferHypothesisFinset p q π_in).card := Finset.card_filter_le _ _
      _ = q.factorial := (transfer_task1_to_task2_hypothesis_card hqp π_in).2.1
  have hsep : ∀ f ∈ Hwrong, 1 / (q : ℝ) ≤ disagreeFrac f (relabelFoldedTarget π_in π_out) := by
    intro f hf
    have hfmem := (Finset.mem_filter.mp hf).1
    have hfne := (Finset.mem_filter.mp hf).2
    obtain ⟨π_out', -, rfl⟩ := Finset.mem_image.mp hfmem
    have hne : π_out' ≠ π_out := fun heq => hfne (heq ▸ rfl)
    exact transfer_disagreeFrac_ge hqp π_in hne
  have hexp_bound : (q.factorial : ℝ) * Real.exp (-(n : ℝ) * (1 / (q : ℝ))) ≤ δ := by
    have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hlog_le : Real.log ((q.factorial : ℝ) / δ) ≤ (n : ℝ) / (q : ℝ) :=
      (le_div_iff₀ hq_pos).mpr (by linarith)
    have harg : -(n : ℝ) * (1 / (q : ℝ)) ≤ -Real.log ((q.factorial : ℝ) / δ) := by
      have : -(n : ℝ) * (1 / (q : ℝ)) = -((n : ℝ) / (q : ℝ)) := by ring
      rw [this]; linarith
    calc (q.factorial : ℝ) * Real.exp (-(n : ℝ) * (1 / (q : ℝ)))
        ≤ (q.factorial : ℝ) * Real.exp (-Real.log ((q.factorial : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hfac_pos.le
      _ = (q.factorial : ℝ) * ((q.factorial : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hfac_pos hδ0)]
      _ = δ := by field_simp [hfac_pos.ne', hδ0.ne']
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ⊆
        ⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨(mem_transferHypothesisFinset π_in f).mpr hfH, hfne⟩) hfit
  have hsum_exp :
      ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
        disagreeFrac f (relabelFoldedTarget π_in π_out))) ≤ ENNReal.ofReal δ := by
    calc ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            disagreeFrac f (relabelFoldedTarget π_in π_out)))
        ≤ ∑ _f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) := by
          refine Finset.sum_le_sum fun f hf => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have h1 := hsep f hf
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = (Hwrong.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.factorial : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHwrong_card) zero_le
      _ = ENNReal.ofReal ((q.factorial : ℝ) * Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hexp_bound
  constructor
  · intro S hn2 hS
    have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn2
    calc S {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2}
        ≤ S (⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2}) := measure_mono hsub
      _ ≤ ∑ f ∈ Hwrong, S {d | ∀ i, f (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            disagreeFrac f (relabelFoldedTarget π_in π_out))) :=
          Finset.sum_le_sum fun f _ =>
            withoutReplacement_zero_empRisk_le_exp hXpos hnX
              (relabelFoldedTask_deterministic π_in π_out) hS f
      _ ≤ ENNReal.ofReal δ := hsum_exp
  · calc foldedIidDatasetLaw p q π_in π_out n
          {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2}
        ≤ foldedIidDatasetLaw p q π_in π_out n
            (⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2}) := measure_mono hsub
      _ ≤ ∑ f ∈ Hwrong, foldedIidDatasetLaw p q π_in π_out n
            {d | ∀ i, f (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            disagreeFrac f (relabelFoldedTarget π_in π_out))) := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [← foldedDisagreeFrac_eq_disagreeFrac]
          exact folded_iid_zero_empErr_le_exp π_in π_out n f
      _ ≤ ENNReal.ofReal δ := hsum_exp

/-- Explicit `O(q² log (q / δ))` (`p`-independent) specialization of Theorem 4B. -/
theorem transfer_task1_to_task2_sample_complexity_sq {p q n : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ)) :
    (∀ S : BatchSampling (ZMod p × ZMod p) (ZMod q) n,
      n ≤ p * p →
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
      S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ) ∧
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ :=
  transfer_task1_to_task2_sample_complexity hqp π_in π_out hδ0
    ((mul_log_factorial_le_sq_log (Nat.succ_le_of_lt (NeZero.pos q)) hδ0 hδ1).trans hsample)

/-- **Low-Rank Head Bound:** the column space of the Stage-2 folding head
`Architectures.foldModMatrix p q π_in π_out : ZMod q → ZMod p → ℝ` has rank at most `q`. -/
theorem transfer_head_rank_le (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
          Architectures.foldModMatrix p q π_in π_out y s))) ≤ q := by
  calc Module.finrank ℝ
          (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
            Architectures.foldModMatrix p q π_in π_out y s)))
      ≤ Module.finrank ℝ (ZMod q → ℝ) := Submodule.finrank_le _
    _ = Fintype.card (ZMod q) := Module.finrank_pi ℝ
    _ = q := ZMod.card q

/-- Exact definitional identity connecting `Architectures.relabelFoldTarget` and
`Assumptions.Instances.ModArith.relabelFoldedTarget`. -/
theorem relabelFoldTarget_eq_relabelFoldedTarget {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Architectures.relabelFoldTarget p q π_in π_out =
      relabelFoldedTarget π_in π_out := rfl

/-- Downstream `ℝ≥0∞` population risk of adaptation delta `δ` on any `Objects.AdaptSetup`. -/
def adaptEnnRisk {X Y O Θ ΔΘ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (a : AdaptSetup X Y O Θ ΔΘ U T D) (δ : ΔΘ) : ℝ≥0∞ :=
  ∫⁻ z, (a.pretrain.loss (a.adaptedModel δ z.1) z.2).toENNReal ∂(a.downstreamWorld.dataLaw)

/-- Concrete `Objects.AdaptSetup` for Transfer Learning from a frozen pretrained Task-1 `QuadMLP`
backbone (`Architectures.fourierQuadMLP π_in`) to Task 2 via low-rank/sparse head adaptation
`ΔW : ZMod q → ZMod p → ℝ`. -/
def transferAdaptSetup (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    AdaptSetup (ZMod p × ZMod p) (ZMod q) (ZMod q → ℝ)
      ((ZMod p × ZMod p → ZMod p → ℝ) × (ZMod q → ZMod p → ℝ))
      (ZMod q → ZMod p → ℝ) Unit ℕ (Fin n → (ZMod p × ZMod p) × ZMod q) where
  pretrain :=
    { world :=
        { population := uniformOn Set.univ
          task := relabelFoldedTask π_in π_out }
      sampling := foldedWithoutReplacementLaw p q π_in π_out n
      model := fun θ x y => ∑ s : ZMod p, θ.2 y s * θ.1 x s
      algorithm :=
        { init := Measure.dirac ()
          stateLaw := fun _ _ => Measure.dirac ()
          stateLaw_zero := fun _ => rfl
          params := fun _ => (Architectures.quadLogits
            (Architectures.fourierQuadMLP π_in), fun _ _ => 0) }
      loss := fun logits y =>
        if (∀ y' : ZMod q, y' ≠ y → logits y' < logits y) then (0 : EReal) else 1 }
  downstreamWorld :=
    { population := uniformOn Set.univ
      task := relabelFoldedTask π_in π_out }
  combine := fun θ ΔW => (θ.1, fun y s => θ.2 y s + ΔW y s)
  zeroDelta := fun _ _ => 0
  combine_zero := fun θ => by
    rcases θ with ⟨bb, W⟩
    ext <;> simp
  budget :=
    {ΔW | ∃ σ_out : Equiv.Perm (ZMod q), ΔW = Architectures.foldModMatrix p q π_in σ_out}
  pretrainParam := (Architectures.quadLogits
    (Architectures.fourierQuadMLP π_in), fun _ _ => 0)

/-- **Exact `Objects.AdaptSetup` Zero-Error Head Transfer:**
applying `δ* = foldModMatrix p q π_in π_out ∈ a.budget` leaves the pretrained Task-1 `QuadMLP`
backbone completely frozen and reduces downstream Task-2 `adaptEnnRisk` from `1` (at `zeroDelta`,
for `q ≥ 2`) to exact `0`. -/
theorem transfer_adaptSetup_zero_risk {p q : ℕ} [NeZero p] [NeZero q] (hq2 : 2 ≤ q)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    Architectures.foldModMatrix p q π_in π_out ∈
        (transferAdaptSetup p q π_in π_out n).budget ∧
      ((transferAdaptSetup p q π_in π_out n).combine
          (transferAdaptSetup p q π_in π_out n).pretrainParam
          (Architectures.foldModMatrix p q π_in π_out)).1 =
        (transferAdaptSetup p q π_in π_out n).pretrainParam.1 ∧
      adaptEnnRisk (transferAdaptSetup p q π_in π_out n)
        (Architectures.foldModMatrix p q π_in π_out) = 0 ∧
      adaptEnnRisk (transferAdaptSetup p q π_in π_out n)
        (transferAdaptSetup p q π_in π_out n).zeroDelta = 1 := by
  let a := transferAdaptSetup p q π_in π_out n
  let δstar := Architectures.foldModMatrix p q π_in π_out
  have hmem : δstar ∈ a.budget := ⟨π_out, rfl⟩
  have hfrozen : (a.combine a.pretrainParam δstar).1 = a.pretrainParam.1 := rfl
  have hhp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hrisk0 : adaptEnnRisk a δstar = 0 := by
    unfold adaptEnnRisk AdaptSetup.adaptedModel World.dataLaw a transferAdaptSetup
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod p × ZMod p,
        ∫⁻ y,
            (if ∀ y' : ZMod q, y' ≠ y →
                (∑ s : ZMod p, (0 + δstar y' s) *
                  Architectures.quadLogits (Architectures.fourierQuadMLP π_in) x s) <
                (∑ s : ZMod p, (0 + δstar y s) *
                  Architectures.quadLogits (Architectures.fourierQuadMLP π_in) x s)
              then (0 : EReal) else 1).toENNReal
          ∂(relabelFoldedTask π_in π_out x) = 0 := by
      intro ⟨a₁, b₁⟩
      rw [relabelFoldedTask_deterministic π_in π_out (a₁, b₁),
        lintegral_dirac' _ (measurable_of_countable _)]
      have hlogits : ∀ y : ZMod q,
          (∑ s : ZMod p, δstar y s *
            Architectures.quadLogits (Architectures.fourierQuadMLP π_in) (a₁, b₁) s) =
          if y = relabelFoldedTarget π_in π_out (a₁, b₁) then (p : ℝ) else 0 := by
        intro y
        have h := Architectures.quadMLP_foldMod_exact π_in π_out a₁ b₁ y
        unfold Architectures.foldModHead at h
        exact h
      have harg : ∀ y' : ZMod q, y' ≠ relabelFoldedTarget π_in π_out (a₁, b₁) →
          (∑ s : ZMod p, δstar y' s *
            Architectures.quadLogits (Architectures.fourierQuadMLP π_in) (a₁, b₁) s) <
          (∑ s : ZMod p, δstar (relabelFoldedTarget π_in π_out (a₁, b₁)) s *
            Architectures.quadLogits (Architectures.fourierQuadMLP π_in) (a₁, b₁) s) := by
        intro y' hy'
        rw [hlogits y', hlogits (relabelFoldedTarget π_in π_out (a₁, b₁))]
        simp [hy', hhp_pos]
      simp only [zero_add]
      rw [ite_eq_left harg]
      simp
    simp_rw [hinner]
    simp
  have hrisk1 : adaptEnnRisk a a.zeroDelta = 1 := by
    unfold adaptEnnRisk AdaptSetup.adaptedModel World.dataLaw a transferAdaptSetup
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod p × ZMod p,
        ∫⁻ y,
            (if ∀ y' : ZMod q, y' ≠ y →
                (∑ s : ZMod p, ((0 : ℝ) + 0) *
                  Architectures.quadLogits (Architectures.fourierQuadMLP π_in) x s) <
                (∑ s : ZMod p, ((0 : ℝ) + 0) *
                  Architectures.quadLogits (Architectures.fourierQuadMLP π_in) x s)
              then (0 : EReal) else 1).toENNReal
          ∂(relabelFoldedTask π_in π_out x) = 1 := by
      intro x
      rw [relabelFoldedTask_deterministic π_in π_out x,
        lintegral_dirac' _ (measurable_of_countable _)]
      have hlt1 : 1 < Fintype.card (ZMod q) := by rw [ZMod.card]; omega
      obtain ⟨y', hy'⟩ := Fintype.exists_ne_of_one_lt_card hlt1 (relabelFoldedTarget π_in π_out x)
      have hnot : ¬ ∀ y₁ : ZMod q, y₁ ≠ relabelFoldedTarget π_in π_out x → (0 : ℝ) < 0 :=
        fun hall => lt_irrefl (0 : ℝ) (hall y' hy')
      simp only [add_zero, zero_mul, Finset.sum_const_zero, hnot, ↓reduceIte]
      rw [← EReal.coe_one, EReal.toENNReal_of_ne_top (EReal.coe_ne_top 1)]
      simp
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, one_mul]
  exact ⟨hmem, hfrozen, hrisk0, hrisk1⟩

/-- **Theorem 4C (Double Separation: Gauge-Fixed Transfer Learning vs. Training Task 2 from Scratch):**
for primes `q < p` (`17 ≤ p`), `0 < δ ≤ 1`, and ANY sample size `n` in the transfer-wins window
`q² * log (q / δ) ≤ n ≤ (p / 16) * log p` (with `n ≤ p²`), gauge-fixed Transfer Learning
(`Objects.AdaptSetup`) simultaneously achieves factor-`p` parameter savings, factor-`p! / 2`
hypothesis compression, exact-recovery error `≤ δ` under BOTH `WithoutReplacement` and `IID` while
EVERY from-scratch estimator suffers worst-case error `≥ 1 / 4`, and exact zero `adaptEnnRisk`. -/
theorem transfer_beats_scratch_task2 {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn_le : n ≤ p * p)
    (hn_tr : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ))
    (hn_sc : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    (erm_tr : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass p q π_in)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2)
    (A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ((Architectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
        (Architectures.flatLookupCost p q).params) ∧
      (Nat.card (foldedHypothesisClass p q) =
        (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in)) ∧
      (foldedWithoutReplacementLaw p q π_in π_out n
          {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (foldedIidDatasetLaw p q π_in π_out n
          {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod p),
            foldedWithoutReplacementLaw p q π_in' π_out n
              {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      (ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod p),
            foldedIidDatasetLaw p q π_in' π_out n
              {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      (adaptEnnRisk (transferAdaptSetup p q π_in π_out n)
          (Architectures.foldModMatrix p q π_in π_out) = 0) := by
  have hparam : (Architectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
      (Architectures.flatLookupCost p q).params :=
    (Architectures.compositional_vs_flat_param_bound (by omega)
      (Nat.succ_le_of_lt (NeZero.pos q)) π_in π_out).1
  have hcard := ((transfer_task1_to_task2_hypothesis_card hqp.le π_in).2.2 hp hq hqp).1
  have htr_bounds := transfer_task1_to_task2_sample_complexity_sq hqp.le π_in π_out hδ0 hδ1 hn_tr
  have herm_sub : ∀ S : BatchSampling (ZMod p × ZMod p) (ZMod q) n,
      S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 →
      S {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤
        S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} := by
    intro S hfull
    have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
          erm_tr d ≠ relabelFoldedTarget π_in π_out} ⊆
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} := by
      rintro d ⟨hr, hne⟩
      exact ⟨erm_tr d, herm_mem d, hne, herm_fit d hr⟩
    have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          erm_tr d ≠ relabelFoldedTarget π_in π_out} ⊆
        {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
          erm_tr d ≠ relabelFoldedTarget π_in π_out} ∪
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by
      intro d hd
      by_cases hr : ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1
      · exact Or.inl ⟨hr, hd⟩
      · exact Or.inr hr
    calc S {d | erm_tr d ≠ relabelFoldedTarget π_in π_out}
        ≤ S ({d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm_tr d ≠ relabelFoldedTarget π_in π_out} ∪
            {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1}) := measure_mono hcov
      _ ≤ S {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm_tr d ≠ relabelFoldedTarget π_in π_out} +
            S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := measure_union_le _ _
      _ = S {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm_tr d ≠ relabelFoldedTarget π_in π_out} := by rw [hfull, add_zero]
      _ ≤ S {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} := measure_mono hsub
  have hfull_wor :
      foldedWithoutReplacementLaw p q π_in π_out n
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out)
          (foldedWithoutReplacementLaw_withoutReplacement π_in π_out n),
        Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hfull_iid :
      foldedIidDatasetLaw p q π_in π_out n
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [foldedIidDatasetLaw_eq_map,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have htr_wor :
      foldedWithoutReplacementLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ :=
    (herm_sub _ hfull_wor).trans
      (htr_bounds.1 _ hn_le (foldedWithoutReplacementLaw_withoutReplacement π_in π_out n))
  have htr_iid :
      foldedIidDatasetLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ :=
    (herm_sub _ hfull_iid).trans htr_bounds.2
  have hsc_wor := folded_withoutReplacement_minimax_exact_recovery_lower_bound
    hp hq hqp hp17 π_out hn_sc
    (fun π_in' => foldedWithoutReplacementLaw p q π_in' π_out n)
    (fun π_in' => foldedWithoutReplacementLaw_withoutReplacement π_in' π_out n) A_scratch
  have hn_sc_iid : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  have hsc_iid := folded_iid_minimax_exact_recovery_lower_bound
    hp hq hqp hp17 π_out hn_sc_iid A_scratch
  have hadapt := transfer_adaptSetup_zero_risk hq.two_le π_in π_out n
  exact ⟨hparam, hcard, htr_wor, htr_iid, hsc_wor, hsc_iid, hadapt.2.2.1⟩

/-- **Sample-Complexity & Minimax-Error Separation Corollary (Gauge-Fixed Stage-1 Backbone)**:
extracts the 4-part statistical separation directly from `transfer_beats_scratch_task2`. -/
theorem transfer_beats_scratch_sample_separation {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn_le : n ≤ p * p)
    (hn_tr : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ))
    (hn_sc : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    (erm_tr : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass p q π_in)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2)
    (A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    (foldedWithoutReplacementLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (foldedIidDatasetLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod p),
          foldedWithoutReplacementLaw p q π_in' π_out n
            {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      (ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod p),
          foldedIidDatasetLaw p q π_in' π_out n
            {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) := by
  have h := transfer_beats_scratch_task2 hp hq hqp hp17 π_in π_out hδ0 hδ1 hn_le hn_tr hn_sc
    erm_tr herm_mem herm_fit A_scratch
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Asymptotically Unbounded Sample-Complexity Separation:**
for any fixed output modulus `m : ℕ`, confidence parameter `δ : ℝ`, and ANY factor `M : ℝ`,
eventually as `p → ∞` the from-scratch lower-bound threshold `(p / 16) * log p` exceeds `M` times
the `p`-independent transfer sample complexity `m² * log (m / δ)`. -/
theorem transfer_beats_scratch_unbounded_ratio (m : ℕ) (δ M : ℝ) :
    ∀ᶠ p : ℕ in Filter.atTop,
      M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ)) <
        (p : ℝ) / 16 * Real.log (p : ℝ) := by
  have hC_tend : Filter.Tendsto (fun p : ℕ => (p : ℝ) / 16) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  have hev_big : ∀ᶠ p : ℕ in Filter.atTop,
      M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ)) < (p : ℝ) / 16 :=
    hC_tend.eventually_gt_atTop _
  filter_upwards [Filter.eventually_ge_atTop 3, hev_big] with p hp3 hbig
  have hlogp_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    have he3 : Real.exp 1 < (p : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have hp16_pos : (0 : ℝ) < (p : ℝ) / 16 := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  calc M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ))
      < (p : ℝ) / 16 := hbig
    _ = (p : ℝ) / 16 * 1 := (mul_one _).symm
    _ < (p : ℝ) / 16 * Real.log (p : ℝ) := mul_lt_mul_of_pos_left hlogp_gt1 hp16_pos

end TransferAdaptation

/-! ## Section 5: Canonical `Problems.TheoremFamily` Exports & Kernel-Checked Dominance Edges -/

section FamiliesAndDominance

/-! ### 5.1 Adversarial Online Families & Dominance -/

/-- `TheoremFamily`: Task-1 Halving `worstCaseRegret` upper bound (`≤ p * (log₂ p + 1)`) on
`Objects.AdvOnlineSetup`. -/
def task1AdvOnlineHalvingFamily (p : ℕ) [NeZero p] (T : ℕ) :
    TheoremFamily (AdvOnlineSetup (ZMod p × ZMod p) (ZMod p) (ZMod p)
      (ZMod p × ZMod p → ZMod p)) where
  region := {s | s = realizableAdvOnlineSetup (task1HypothesisFinset p)}
  conclusion := fun s =>
    worstCaseRegret s
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) T ≤
      ENNReal.ofReal ((p * (Nat.log 2 p + 1) : ℕ) : ℝ)
  family := .generalization
  signature :=
    { observable := .regret
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := by
    rintro s rfl
    exact task1_advOnline_worstCaseRegret_le p T

/-- **Kernel-Checked Dominance (`General Halving Regret ⪰ Task-1 Halving Regret`)**:
`ExpandedAssumptions.halvingAdvOnlineRegretFamily` (`Nat.log 2 |H|`) formally dominates
`task1AdvOnlineHalvingFamily` (`p * (Nat.log 2 p + 1)`). -/
theorem generalHalving_dominates_task1AdvOnline (p : ℕ) [NeZero p] (T : ℕ) :
    Dominates
      (halvingAdvOnlineRegretFamily (task1HypothesisFinset p)
        (task1HypothesisFinset_nonempty p) T).toClaimSpec
      (task1AdvOnlineHalvingFamily p T).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hgen => ?_⟩
  have hlog_le : Nat.log 2 (task1HypothesisFinset p).card ≤ p * (Nat.log 2 p + 1) := by
    rw [card_task1HypothesisFinset p]
    exact (Nat.log_mono_right ((Nat.div_le_self _ _).trans (factorial_le_pow_nat p))).trans
      (nat_log_two_pow_self_le p)
  exact hgen.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog_le))

/-- `TheoremFamily`: Task-2 Halving `worstCaseRegret` upper bound on `Objects.AdvOnlineSetup`. -/
def task2AdvOnlineHalvingFamily {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (T : ℕ) :
    TheoremFamily (AdvOnlineSetup (ZMod p × ZMod p) (ZMod q) (ZMod q)
      (ZMod p × ZMod p → ZMod q)) where
  region := {s | s = realizableAdvOnlineSetup (foldedHypothesisFinset p q)}
  conclusion := fun s =>
    worstCaseRegret s
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) T ≤
      ENNReal.ofReal ((p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) : ℕ) : ℝ)
  family := .generalization
  signature :=
    { observable := .regret
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := by
    rintro s rfl
    exact task2_advOnline_worstCaseRegret_le hp hq hqp T

/-- `TheoremFamily`: Task-1 sharp `p - 3` adaptive-adversary minimax regret lower bound. -/
def task1AdvOnlineSharpLowerFamily (p : ℕ) [NeZero p] (hp : 4 ≤ p) :
    TheoremFamily (AdvOnlineSetup (ZMod p × ZMod p) (ZMod p) (ZMod p)
      (ZMod p × ZMod p → ZMod p)) where
  region := {s | s = realizableAdvOnlineSetup (task1HypothesisFinset p)}
  conclusion := fun s =>
    ENNReal.ofReal ((p - 3 : ℕ) : ℝ) ≤ minimaxRegret s Set.univ (p - 3)
  family := .limits
  signature :=
    { observable := .regret
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := by
    rintro s rfl
    exact task1_advOnline_minimaxRegret_ge p hp

/-- `TheoremFamily`: Task-1 oblivious shattered-set `(p - 1) / 4` minimax regret lower bound at
horizon `p - 3` (weakened from horizon `(p - 1) / 4` for direct dominance comparison). -/
def task1AdvOnlineShatteredLowerFamily (p : ℕ) [NeZero p] (hp : 4 ≤ p) :
    TheoremFamily (AdvOnlineSetup (ZMod p × ZMod p) (ZMod p) (ZMod p)
      (ZMod p × ZMod p → ZMod p)) where
  region := {s | s = realizableAdvOnlineSetup (task1HypothesisFinset p)}
  conclusion := fun s =>
    ENNReal.ofReal (((p - 1) / 4 : ℕ) : ℝ) ≤ minimaxRegret s Set.univ (p - 3)
  family := .limits
  signature :=
    { observable := .regret
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := by
    rintro s rfl
    have hle : ((p - 1) / 4 : ℕ) ≤ p - 3 := by omega
    exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)).trans
      (task1_advOnline_minimaxRegret_ge p hp)

/-- **Kernel-Checked Dominance (`Task-1 Sharp p - 3 Lower ⪰ Oblivious Shattered (p - 1)/4 Lower`)**:
for every `p ≥ 4`, the adaptive-adversary `p - 3` minimax regret bound formally dominates the
`(p - 1) / 4` shattered-set lower bound under `Problems.Dominates`. -/
theorem task1SharpLower_dominates_shatteredLower (p : ℕ) [NeZero p] (hp : 4 ≤ p) :
    Dominates
      (task1AdvOnlineSharpLowerFamily p hp).toClaimSpec
      (task1AdvOnlineShatteredLowerFamily p hp).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hsharp => ?_⟩
  have hle : ((p - 1) / 4 : ℕ) ≤ p - 3 := by omega
  exact (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle)).trans hsharp

/-! ### 5.2 Block-Independent & `β`-Mixing Families & Dominance -/

/-- `TheoremFamily`: Task-1 approximate `β`-mixing PAC bound. -/
def task1BetaMixingPACFamily (p n τ : ℕ) [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) (β : ℝ≥0∞) (ε : ℝ) :
    TheoremFamily (BatchSampling (ZMod p × ZMod p) (ZMod p) n) where
  region := {S | IsFiniteMeasure S ∧ BetaMixing (iidExampleLaw p π) τ hτ β S}
  conclusion := fun S =>
    S {d | ∃ f ∈ relabelHypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelTarget π)} ≤
      ENNReal.ofReal
        ((((p.factorial / Nat.totient p : ℕ) : ℝ)) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun S ⟨hfin, hmix⟩ => by
    have : IsFiniteMeasure S := hfin
    exact task1_betaMixing_pac_bound hτ π hmix ε

/-- `TheoremFamily`: Task-1 exact block-independent PAC bound. -/
def task1BlockMixingPACFamily (p n τ : ℕ) [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) (ε : ℝ) :
    TheoremFamily (BatchSampling (ZMod p × ZMod p) (ZMod p) n) where
  region := {S | IsFiniteMeasure S ∧ BlockIndependent (iidExampleLaw p π) τ hτ S}
  conclusion := fun S =>
    S {d | ∃ f ∈ relabelHypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelTarget π)} ≤
      ENNReal.ofReal
        ((((p.factorial / Nat.totient p : ℕ) : ℝ)) * Real.exp (-((n / τ : ℕ) : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun _ ⟨_, hB⟩ => task1_blockMixing_pac_bound hτ π hB ε

/-- **Kernel-Checked Dominance (`Task-1 BetaMixing (β = 0) ⪰ BlockIndependent PAC`)**. -/
theorem task1BetaMixingPAC_dominates_blockMixing (p n τ : ℕ) [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) (ε : ℝ) :
    Dominates
      (task1BetaMixingPACFamily p n τ hτ π 0 ε).toClaimSpec
      (task1BlockMixingPACFamily p n τ hτ π ε).toClaimSpec := by
  refine ⟨fun S ⟨hfin, hB⟩ => ⟨hfin, hB.betaMixing_zero⟩, fun S _ hbeta => ?_⟩
  simpa [task1BetaMixingPACFamily, task1BlockMixingPACFamily] using hbeta

/-- `TheoremFamily`: Task-1 sharp `Θ(τ p log p)` `β`-mixing exact recovery bound. -/
def task1BetaMixingExactRecoveryFamily (p n τ : ℕ) [NeZero p] (hp : 2 ≤ p) (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) (β : ℝ≥0∞) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    TheoremFamily (BatchSampling (ZMod p × ZMod p) (ZMod p) n) where
  region := {S | IsFiniteMeasure S ∧ BetaMixing (iidExampleLaw p π) τ hτ β S}
  conclusion := fun S =>
    S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧
        ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ + β
  family := .generalization
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun S ⟨hfin, hmix⟩ => by
    have : IsFiniteMeasure S := hfin
    exact task1_betaMixing_exact_recovery_bound hp hτ π hmix hδ0 hδ1 hsample

/-- `TheoremFamily`: Task-1 sharp `Θ(τ p log p)` block-independent exact recovery bound. -/
def task1BlockMixingExactRecoveryFamily (p n τ : ℕ) [NeZero p] (hp : 2 ≤ p) (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    TheoremFamily (BatchSampling (ZMod p × ZMod p) (ZMod p) n) where
  region := {S | IsFiniteMeasure S ∧ BlockIndependent (iidExampleLaw p π) τ hτ S}
  conclusion := fun S =>
    S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π ∧
        ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun _ ⟨_, hB⟩ => task1_blockMixing_exact_recovery_bound hp hτ π hB hδ0 hδ1 hsample

/-- **Kernel-Checked Dominance (`Task-1 BetaMixing (β = 0) ⪰ BlockIndependent Exact Recovery`)**. -/
theorem task1BetaMixingExactRecovery_dominates_blockMixing (p n τ : ℕ) [NeZero p]
    (hp : 2 ≤ p) (hτ : 1 ≤ τ) (π : Equiv.Perm (ZMod p)) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    Dominates
      (task1BetaMixingExactRecoveryFamily p n τ hp hτ π 0 δ hδ0 hδ1 hsample).toClaimSpec
      (task1BlockMixingExactRecoveryFamily p n τ hp hτ π δ hδ0 hδ1 hsample).toClaimSpec := by
  refine ⟨fun S ⟨hfin, hB⟩ => ⟨hfin, hB.betaMixing_zero⟩, fun S _ hbeta => ?_⟩
  simpa [task1BetaMixingExactRecoveryFamily, task1BlockMixingExactRecoveryFamily] using hbeta

/-- `TheoremFamily`: Task-2 approximate `β`-mixing PAC bound. -/
def task2BetaMixingPACFamily {p q : ℕ} (n τ : ℕ) [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (β : ℝ≥0∞) (ε : ℝ) :
    TheoremFamily (BatchSampling (ZMod p × ZMod p) (ZMod q) n) where
  region := {S | IsFiniteMeasure S ∧ BetaMixing (foldedIidExampleLaw p q π_in π_out) τ hτ β S}
  conclusion := fun S =>
    S {d | ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((p.factorial * q.factorial) / 2 : ℕ) : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun S ⟨hfin, hmix⟩ => by
    have : IsFiniteMeasure S := hfin
    exact task2_betaMixing_pac_bound hp hq hqp hτ π_in π_out hmix ε

/-- `TheoremFamily`: Task-2 exact block-independent PAC bound. -/
def task2BlockMixingPACFamily {p q : ℕ} (n τ : ℕ) [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (ε : ℝ) :
    TheoremFamily (BatchSampling (ZMod p × ZMod p) (ZMod q) n) where
  region := {S | IsFiniteMeasure S ∧ BlockIndependent (foldedIidExampleLaw p q π_in π_out) τ hτ S}
  conclusion := fun S =>
    S {d | ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((p.factorial * q.factorial) / 2 : ℕ) : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun _ ⟨_, hB⟩ => task2_blockMixing_pac_bound hp hq hqp hτ π_in π_out hB ε

/-- **Kernel-Checked Dominance (`Task-2 BetaMixing (β = 0) ⪰ BlockIndependent PAC`)**. -/
theorem task2BetaMixingPAC_dominates_blockMixing {p q : ℕ} (n τ : ℕ) [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (ε : ℝ) :
    Dominates
      (task2BetaMixingPACFamily n τ hp hq hqp hτ π_in π_out 0 ε).toClaimSpec
      (task2BlockMixingPACFamily n τ hp hq hqp hτ π_in π_out ε).toClaimSpec := by
  refine ⟨fun S ⟨hfin, hB⟩ => ⟨hfin, hB.betaMixing_zero⟩, fun S _ hbeta => ?_⟩
  simpa [task2BetaMixingPACFamily, task2BlockMixingPACFamily] using hbeta

/-! ### 5.3 Asymptotic `FamilySetup ℕ` Phase-Transition Family -/

/-- Bundled supercritical/subcritical sample-schedule pair for the Task-1 scaling phase transition. -/
structure Task1ScalingPair where
  n_sup : ℕ → ℕ
  n_sub : ℕ → ℕ
  πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1))

/-- `TheoremFamily`: sharp `n / (p log p)` `Filter.Tendsto` phase transition on `FamilySetup ℕ`. -/
def task1ScalingPhaseTransitionFamily : TheoremFamily Task1ScalingPair where
  region := {I |
    (∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (I.n_sup p : ℝ) ∧ I.n_sup p ≤ p * p) ∧
    (∀ᶠ p : ℕ in Filter.atTop,
      (I.n_sub p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ))}
  conclusion := fun I =>
    Filter.Tendsto (familyClassRiskCurve (task1FamilySetup I.n_sup I.πs))
        (task1FamilySetup I.n_sup I.πs).indexFilter (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (I.n_sup p))
        (task1FamilySetup I.n_sup I.πs).indexFilter (nhds 0) ∧
      (∀ᶠ p : ℕ in (task1FamilySetup I.n_sub I.πs).indexFilter,
        ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (I.n_sub p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (I.n_sub p))
        (task1FamilySetup I.n_sub I.πs).indexFilter (nhds 0)
  family := .generalization
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .limitEndpoint
      quantifier := .asymptotic
      modality := .separation }
  proved := fun I ⟨hsup, hsub⟩ => task1_familySetup_phase_transition I.n_sup I.n_sub I.πs hsup hsub

/-! ### 5.4 Transfer Learning Families & Dominance -/

/-- Bundled `(n, δ)` sample-complexity query for gauge-fixed Task-1 → Task-2 head transfer. -/
structure TransferSampleQuery where
  n : ℕ
  δ : ℝ

/-- `TheoremFamily`: tight `q * log (q! / δ)` transfer sample-complexity bound. -/
def transferHeadSampleComplexityFamily {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    TheoremFamily TransferSampleQuery where
  region := {Q | 0 < Q.δ ∧ Q.δ ≤ 1 ∧ (q : ℝ) * Real.log ((q.factorial : ℝ) / Q.δ) ≤ (Q.n : ℝ)}
  conclusion := fun Q =>
    (∀ S : BatchSampling (ZMod p × ZMod p) (ZMod q) Q.n,
      Q.n ≤ p * p →
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
      S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal Q.δ) ∧
    foldedIidDatasetLaw p q π_in π_out Q.n
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal Q.δ
  family := .generalization
  signature :=
    { observable := .adaptationForgetting
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun _ ⟨hδ0, _, hs⟩ => transfer_task1_to_task2_sample_complexity hqp π_in π_out hδ0 hs

/-- `TheoremFamily`: looser `q² * log (q / δ)` transfer sample-complexity bound. -/
def transferHeadSampleComplexitySqFamily {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    TheoremFamily TransferSampleQuery where
  region := {Q | 0 < Q.δ ∧ Q.δ ≤ 1 ∧ (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / Q.δ) ≤ (Q.n : ℝ)}
  conclusion := fun Q =>
    (∀ S : BatchSampling (ZMod p × ZMod p) (ZMod q) Q.n,
      Q.n ≤ p * p →
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
      S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal Q.δ) ∧
    foldedIidDatasetLaw p q π_in π_out Q.n
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal Q.δ
  family := .generalization
  signature :=
    { observable := .adaptationForgetting
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun _ ⟨hδ0, hδ1, hs⟩ =>
    transfer_task1_to_task2_sample_complexity_sq hqp π_in π_out hδ0 hδ1 hs

/-- **Kernel-Checked Dominance (`q * log(q! / δ) ⪰ q² * log(q / δ)`)**:
the factorial-log transfer sample-complexity family formally dominates the quadratic-log family. -/
theorem transferSampleComplexity_dominates_sq {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Dominates
      (transferHeadSampleComplexityFamily hqp π_in π_out).toClaimSpec
      (transferHeadSampleComplexitySqFamily hqp π_in π_out).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro Q ⟨hδ0, hδ1, hsq⟩
  exact ⟨hδ0, hδ1,
    (mul_log_factorial_le_sq_log (Nat.succ_le_of_lt (NeZero.pos q)) hδ0 hδ1).trans hsq⟩

/-- Bundled instance comparing a gauge-fixed transfer ERM against an arbitrary from-scratch
estimator on Task 2. -/
structure TransferVsScratchInstance (p q n : ℕ) [NeZero p] [NeZero q] where
  π_in : Equiv.Perm (ZMod p)
  π_out : Equiv.Perm (ZMod q)
  δ : ℝ
  erm_tr : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)
  A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)

/-- `TheoremFamily`: full 7-part double parameter + sample-complexity separation of transfer
learning over from-scratch Task-2 training. -/
def transferBeatsScratchFamily {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p) (hn_le : n ≤ p * p) :
    TheoremFamily (TransferVsScratchInstance p q n) where
  region := {I |
    0 < I.δ ∧ I.δ ≤ 1 ∧
    (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / I.δ) ≤ (n : ℝ) ∧
    (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ) ∧
    (∀ d, I.erm_tr d ∈ transferHypothesisClass p q I.π_in) ∧
    (∀ d, (∀ i, (d i).2 = relabelFoldedTarget I.π_in I.π_out (d i).1) →
      ∀ i, I.erm_tr d (d i).1 = (d i).2)}
  conclusion := fun I =>
    ((Architectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
        (Architectures.flatLookupCost p q).params) ∧
      (Nat.card (foldedHypothesisClass p q) =
        (p.factorial / 2) * Nat.card (transferHypothesisClass p q I.π_in)) ∧
      (foldedWithoutReplacementLaw p q I.π_in I.π_out n
          {d | I.erm_tr d ≠ relabelFoldedTarget I.π_in I.π_out} ≤ ENNReal.ofReal I.δ) ∧
      (foldedIidDatasetLaw p q I.π_in I.π_out n
          {d | I.erm_tr d ≠ relabelFoldedTarget I.π_in I.π_out} ≤ ENNReal.ofReal I.δ) ∧
      (ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod p),
            foldedWithoutReplacementLaw p q π_in' I.π_out n
              {d | I.A_scratch d ≠ relabelFoldedTarget π_in' I.π_out}) ∧
      (ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod p),
            foldedIidDatasetLaw p q π_in' I.π_out n
              {d | I.A_scratch d ≠ relabelFoldedTarget π_in' I.π_out}) ∧
      (adaptEnnRisk (transferAdaptSetup p q I.π_in I.π_out n)
          (Architectures.foldModMatrix p q I.π_in I.π_out) = 0)
  family := .generalization
  signature :=
    { observable := .adaptationForgetting
      operator := .pairedSeparation
      quantifier := .minimax
      modality := .separation }
  proved := fun I ⟨hδ0, hδ1, hn_tr, hn_sc, hmem, hfit⟩ =>
    transfer_beats_scratch_task2 hp hq hqp hp17 I.π_in I.π_out hδ0 hδ1 hn_le hn_tr hn_sc
      I.erm_tr hmem hfit I.A_scratch

/-- `TheoremFamily`: 4-part statistical separation corollary of transfer learning vs. from-scratch. -/
def transferSampleSeparationFamily {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p) (hn_le : n ≤ p * p) :
    TheoremFamily (TransferVsScratchInstance p q n) where
  region := (transferBeatsScratchFamily (n := n) hp hq hqp hp17 hn_le).region
  conclusion := fun I =>
    (foldedWithoutReplacementLaw p q I.π_in I.π_out n
        {d | I.erm_tr d ≠ relabelFoldedTarget I.π_in I.π_out} ≤ ENNReal.ofReal I.δ) ∧
      (foldedIidDatasetLaw p q I.π_in I.π_out n
        {d | I.erm_tr d ≠ relabelFoldedTarget I.π_in I.π_out} ≤ ENNReal.ofReal I.δ) ∧
      (ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod p),
          foldedWithoutReplacementLaw p q π_in' I.π_out n
            {d | I.A_scratch d ≠ relabelFoldedTarget π_in' I.π_out}) ∧
      (ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod p),
          foldedIidDatasetLaw p q π_in' I.π_out n
            {d | I.A_scratch d ≠ relabelFoldedTarget π_in' I.π_out})
  family := .generalization
  signature :=
    { observable := .adaptationForgetting
      operator := .pairedSeparation
      quantifier := .minimax
      modality := .separation }
  proved := fun I ⟨hδ0, hδ1, hn_tr, hn_sc, hmem, hfit⟩ =>
    transfer_beats_scratch_sample_separation hp hq hqp hp17 I.π_in I.π_out hδ0 hδ1 hn_le hn_tr hn_sc
      I.erm_tr hmem hfit I.A_scratch

/-- **Kernel-Checked Dominance (`Double Separation ⪰ Statistical Sample Separation`)**. -/
theorem transferBeatsScratch_dominates_sampleSeparation {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p) (hn_le : n ≤ p * p) :
    Dominates
      (transferBeatsScratchFamily (n := n) hp hq hqp hp17 hn_le).toClaimSpec
      (transferSampleSeparationFamily (n := n) hp hq hqp hp17 hn_le).toClaimSpec :=
  ⟨Set.Subset.rfl, fun _ _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩

/-- `TheoremFamily`: exact `Objects.AdaptSetup` zero-risk transfer vs. unit baseline risk. -/
def transferAdaptZeroRiskFamily {p q : ℕ} [NeZero p] [NeZero q] (hq2 : 2 ≤ q) (n : ℕ) :
    TheoremFamily (Equiv.Perm (ZMod p) × Equiv.Perm (ZMod q)) where
  region := Set.univ
  conclusion := fun pair =>
    Architectures.foldModMatrix p q pair.1 pair.2 ∈
        (transferAdaptSetup p q pair.1 pair.2 n).budget ∧
      adaptEnnRisk (transferAdaptSetup p q pair.1 pair.2 n)
        (Architectures.foldModMatrix p q pair.1 pair.2) = 0 ∧
      adaptEnnRisk (transferAdaptSetup p q pair.1 pair.2 n)
        (transferAdaptSetup p q pair.1 pair.2 n).zeroDelta = 1
  family := .representation
  signature :=
    { observable := .adaptationForgetting
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun pair _ => by
    have h := transfer_adaptSetup_zero_risk hq2 pair.1 pair.2 n
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end FamiliesAndDominance

end OpenTheory.Theorems.Instances.ModArith.ExpandedAssumptions
