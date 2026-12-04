import Assumptions.Generative.Contexts
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Foundations.Probability.TotalVariation
import Theory.Generative.FiniteWithoutReplacement
import Theory.Generative.ExpandedAssumptionsTheory
import Theory.Instances.ModArith.RelabelledModAdd
import Theory.Instances.ModArith.RelabelledModAddSampling
import Theory.Instances.ModArith.ModArithArchitectures
import Theory.Instances.ModArith.FoldedModAdd
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Modular-Addition Specializations of Expanded Assumption Families

Layer-3 Modular Addition specializations split from `Theory.Generative.ExpandedAssumptionsTheory`:
* Adversarial online Halving upper bounds and `p - 3` minimax lower bounds for Task 1 and Task 2.
* Block/`β`-mixing non-IID PAC bounds for Task 1 and Task 2.
* Asymptotic `Filter.Tendsto` `ScaleContext` phase transition for Task 1.
* Task 1 → Task 2 `AdaptContext` transfer learning beating from-scratch by unbounded sample ratio.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Classical ENNReal

namespace OpenTheory.Instances.ModArith.ExpandedAssumptions

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative
open OpenTheory.Generative.FiniteWithoutReplacement
open OpenTheory.Generative.ExpandedAssumptionsTheory
open OpenTheory.Generative.RelabelledModAdd
open OpenTheory.Generative.RelabelledModAddSampling
open OpenTheory.Generative.FoldedModAdd
open OpenTheory.Probability

section OnlineAdversarialModArith

/-- Finite Task-1 hypothesis class `hypothesisClass p` as a `Finset`. -/
def task1HypothesisFinset (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p → ZMod p) :=
  Finset.univ.image (relabelTarget (p := p))

theorem task1HypothesisFinset_nonempty (p : ℕ) [NeZero p] :
    (task1HypothesisFinset p).Nonempty :=
  ⟨relabelTarget 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩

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

/-- **Theorem 2B (Task-1 Adversarial Online Mistake Bound — `O(p log p)`):**
on ANY realizable adversarial sequence for relabelled modular addition modulo `p`, the Halving
algorithm makes `M` mistakes satisfying `2 ^ M ≤ p! / φ(p)`, `M ≤ Nat.log 2 (p! / φ(p))`,
and `M ≤ p * (Nat.log 2 p + 1)`. -/
theorem task1_online_adversarial_mistake_bound (p : ℕ) [NeZero p]
    {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod p)
    (hreal : ∃ f ∈ hypothesisClass p, ∀ t : Fin T, f (seq t).1 = (seq t).2) :
    2 ^ onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p.factorial / Nat.totient p ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        Nat.log 2 (p.factorial / Nat.totient p) ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p * (Nat.log 2 p + 1) := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p := by
    have himg : (task1HypothesisFinset p).card = Nat.card (hypothesisClass p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext f
      simp [task1HypothesisFinset, hypothesisClass, Set.mem_range]
    rw [himg, card_hypothesisClass p]
  have hrealH : ∃ hstar ∈ task1HypothesisFinset p, ∀ t : Fin T, hstar (seq t).1 = (seq t).2 := by
    obtain ⟨f, hf, hfit⟩ := hreal
    exact ⟨f, by simpa [task1HypothesisFinset, hypothesisClass, Set.mem_range] using hf, hfit⟩
  obtain ⟨hpow, hlog⟩ := halving_mistake_bound (task1HypothesisFinset p)
    (task1HypothesisFinset_nonempty p) seq hrealH
  rw [hcard] at hpow hlog
  have hle_pow : p.factorial / Nat.totient p ≤ p ^ p :=
    (Nat.div_le_self _ _).trans (factorial_le_pow_nat p)
  have hlog_le : Nat.log 2 (p.factorial / Nat.totient p) ≤ p * (Nat.log 2 p + 1) :=
    (Nat.log_mono_right hle_pow).trans (nat_log_two_pow_self_le p)
  exact ⟨hpow, hlog, hlog.trans hlog_le⟩

/-- **Theorem 2B' (Task-2 Adversarial Online Mistake Bound — `O(p log p + q log q)`):**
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
across `hypothesisClass p`. -/
theorem task1_shattered_set (p : ℕ) [NeZero p] :
    (∀ i : Fin ((p - 1) / 4), (task1ShatteredPair p i).1 ≠ (task1ShatteredPair p i).2) ∧
      ∀ b : Fin ((p - 1) / 4) → Bool, ∃ f ∈ hypothesisClass p,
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

/-- **Task-1 Sharp Adaptive-Adversary Online Lower Bound (`p - 3` mistakes, strictly beating
`⌊(p - 1)/2⌋` for every `p ≥ 5`):**
for EVERY deterministic online learner `L` on `ZMod p × ZMod p → ZMod p`, an adaptive adversary
querying the generator chain `(1, y_0), (1, y_1), ..., (1, y_{p-4})` while selecting an unused
symbol `y_{t+1} ≠ L_pred` forces `p - 3` mistakes on a sequence realizable by `hypothesisClass p`. -/
theorem task1_adversarial_online_mistake_lower_bound (p : ℕ) [NeZero p] (hp : 4 ≤ p)
    (L : (t : ℕ) → (Fin t → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ∃ seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p,
      (∃ f ∈ hypothesisClass p, ∀ t : Fin (p - 3), f (seq t).1 = (seq t).2) ∧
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
    (ModArithArchitectures.zmodEquivFin p).trans
      (Equiv.ofBijective full
        ((Fintype.bijective_iff_injective_and_card full).mpr
          ⟨hfull_inj, by rw [Fintype.card_fin, ZMod.card]⟩))
  let seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p :=
    fun j => (((1 : ZMod p), vals ⟨j.val + 1, by omega⟩), vals ⟨j.val + 2, by omega⟩)
  refine ⟨seq, ⟨relabelTarget π, ⟨π, rfl⟩, fun t => ?_⟩, ?_⟩
  · have hpi_apply : ∀ k : ℕ, (hk : k < p - 3 + 2) → π ((k : ℕ) : ZMod p) = vals ⟨k, hk⟩ := by
      intro k hk
      have hkp : k < p := by omega
      change full (ModArithArchitectures.zmodEquivFin p ((k : ℕ) : ZMod p)) = vals ⟨k, hk⟩
      have hv : (ModArithArchitectures.zmodEquivFin p ((k : ℕ) : ZMod p)).val = k := by
        simp [ModArithArchitectures.zmodEquivFin, ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
      dsimp only [full]
      have hlt : (ModArithArchitectures.zmodEquivFin p ((k : ℕ) : ZMod p)).val < p - 3 + 2 :=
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

/-- Minimax regret corollary on `AdvOnlineContext` for Task 1:
for every `p ≥ 4`, `minimaxRegret` at horizon `p - 3` is at least `p - 3` (which is
`≥ (p - 1) / 2` for every `p ≥ 5`). -/
theorem task1_advOnline_minimaxRegret_ge (p : ℕ) [NeZero p] (hp : 4 ≤ p) :
    ENNReal.ofReal ((p - 3 : ℕ) : ℝ) ≤
      (realizableAdvOnlineContext (task1HypothesisFinset p)).minimaxRegret Set.univ (p - 3) := by
  unfold AdvOnlineContext.minimaxRegret
  refine le_iInf₂ fun L _ => ?_
  obtain ⟨seq, ⟨hstar, hhstarH, hhstar_fit⟩, hmis⟩ :=
    task1_adversarial_online_mistake_lower_bound p hp L
  have hhstarFin : hstar ∈ task1HypothesisFinset p := by
    simpa [task1HypothesisFinset, hypothesisClass, Set.mem_range] using hhstarH
  have hadm : seq ∈ (realizableAdvOnlineContext (task1HypothesisFinset p)).admissibleSeqs (p - 3) :=
    ⟨hstar, hhstarFin, hhstar_fit⟩
  have hreg :
      (realizableAdvOnlineContext (task1HypothesisFinset p)).seqRegret L (p - 3) seq hstar =
        ((p - 3 : ℕ) : ℝ) := by
    unfold AdvOnlineContext.seqRegret realizableAdvOnlineContext
    dsimp only
    have hcomp0 : ∑ t : Fin (p - 3),
        (@ite ℝ (hstar (seq t).1 = (seq t).2) (Classical.propDecidable _) 0 1) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [hhstar_fit t]
    have hcum :
        (∑ t : Fin (p - 3),
          @ite ℝ (L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2) (Classical.propDecidable _) 0 1) = (onlineMistakeCount L seq : ℝ) := by
      unfold onlineMistakeCount
      have hpt : ∀ t : Fin (p - 3),
          (@ite ℝ (L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2) (Classical.propDecidable _) 0 1) =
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
    rw [hcum, hcomp0, sub_zero, hmis]
  calc ENNReal.ofReal ((p - 3 : ℕ) : ℝ)
      = ENNReal.ofReal
          ((realizableAdvOnlineContext (task1HypothesisFinset p)).seqRegret L (p - 3) seq hstar) := by
        rw [hreg]
    _ ≤ (realizableAdvOnlineContext (task1HypothesisFinset p)).worstCaseRegret L (p - 3) := by
        unfold AdvOnlineContext.worstCaseRegret
        exact le_iSup₂_of_le seq hadm
          (le_iSup₂ (f := fun θ
            (_ : θ ∈ (realizableAdvOnlineContext (task1HypothesisFinset p)).comparatorClass) =>
            ENNReal.ofReal
              ((realizableAdvOnlineContext (task1HypothesisFinset p)).seqRegret L (p - 3) seq θ))
            hstar hhstarFin)


end OnlineAdversarialModArith

section BlockMixingModArith

/-- **Task-1 Block-Mixing PAC Bound:** under any `τ`-block-mixing law with marginal
`iidExampleLaw p π`, failure at risk `> ε` has probability at most
`(p! / φ(p)) * exp (-(n / τ) * ε)`. -/
theorem task1_blockMixing_pac_bound {p n τ : ℕ} [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : BlockSubsampledLaw (iidExampleLaw p π) τ hτ S) (ε : ℝ) :
    S {d | ∃ f ∈ hypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelTarget π)} ≤
      ENNReal.ofReal
        ((((p.factorial / Nat.totient p : ℕ) : ℝ)) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p := by
    have himg : (task1HypothesisFinset p).card = Nat.card (hypothesisClass p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext f; simp [task1HypothesisFinset, hypothesisClass, Set.mem_range]
    rw [himg, card_hypothesisClass p]
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelTarget π)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ task1HypothesisFinset p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelTarget π x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ hypothesisClass p ↔ f ∈ task1HypothesisFinset p := by
      simp [task1HypothesisFinset, hypothesisClass, Set.mem_range]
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

/-- **Task-1 Sharp `Θ(τ * p log p)` Block-Mixing Exact Recovery Bound:**
under any `τ`-block-mixing law with marginal `iidExampleLaw p π`, exact recovery holds with
probability at least `1 - δ` whenever `8 * p * log (4 * p / δ) ≤ n / τ`. -/
theorem task1_blockMixing_exact_recovery_bound {p n τ : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hτ : 1 ≤ τ) (π : Equiv.Perm (ZMod p))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : BlockSubsampledLaw (iidExampleLaw p π) τ hτ S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
        ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ := by
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) :=
    (task1HypothesisFinset p).filter (fun f => f ≠ relabelTarget π)
  let Esub : Set (Fin (n / τ) → (ZMod p × ZMod p) × ZMod p) :=
    ⋃ f ∈ Hwrong, {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2}
  have hEsub_meas : MeasurableSet Esub :=
    MeasurableSet.biUnion (Finset.countable_toSet Hwrong) fun f _ => measurableSet_zero_empRisk f
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i : Fin n, f (d i).1 = (d i).2} ⊆
        blockSubsample n τ hτ ⁻¹' Esub := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
      ⟨by simpa [task1HypothesisFinset, hypothesisClass, Set.mem_range] using hfH, hfne⟩
    exact Set.mem_biUnion hfmem (fun j => hfit (blockSubsampleIdx hτ j))
  calc S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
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

/-- **Task-2 Block-Mixing PAC Bound:** for primes `q < p` and any `τ`-block-mixing law with
marginal `foldedIidExampleLaw p q π_in π_out`, failure at risk `> ε` has probability at most
`((p! * q!) / 2) * exp (-(n / τ) * ε)`. -/
theorem task2_blockMixing_pac_bound {p q n τ : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS : BlockSubsampledLaw (foldedIidExampleLaw p q π_in π_out) τ hτ S)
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

/-! ## Section 4: Asymptotic `Filter.Tendsto` Scaling Laws (`ScaleContext`) -/

section ScalingLaws

/-- Canonical `WithoutReplacement` dataset law for Task 1 at modulus `p`, permutation `π`, and
sample size `n`. -/
def task1WoRLaw (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    Measure (Fin n → (ZMod p × ZMod p) × ZMod p) :=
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
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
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
      if h : ∃ f ∈ hypothesisClass p, ∀ i, f (d i).1 = (d i).2 then h.choose else relabelTarget 1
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
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
      rintro d ⟨hreal, hne⟩
      have hex : ∃ f ∈ hypothesisClass p, ∀ i, f (d i).1 = (d i).2 :=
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
            {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
          measure_mono hsub
  · exact le_rfl

/-- **Theorem 4A (Supercritical Asymptotic Scaling Law — `Filter.Tendsto` to `0`):**
along `Filter.atTop` as `p → ∞`, for ANY supercritical sample schedule `n : ℕ → ℕ` eventually
satisfying `8 * p * log (4 * p * p) ≤ n p ≤ p²` (equivalently `16 * p * log (2 * p) ≤ n p ≤ p²`),
BOTH the ambiguity probability `task1WoRFailureProb p (n p)` and the exact minimax error
`task1WoRMinimaxErr p (n p)` satisfy `O(1 / p)` decay and tend to `0` in `ℝ≥0∞`. -/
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

/-- Prime-filter specialization of Theorem 4A: along primes `p → ∞`, supercritical failure
probability tends to `0`. -/
theorem task1_scaling_law_supercritical_primes_tendsto_zero (n : ℕ → ℕ)
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n p : ℝ) ∧ n p ≤ p * p) :
    Filter.Tendsto (fun p => task1WoRFailureProb p (n p))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) (nhds 0) :=
  (task1_scaling_law_supercritical_tendsto_zero n hsuper).1.mono_left inf_le_left

/-- **Theorem 4B (Subcritical Asymptotic Lower Bound):**
along `Filter.atTop`, for ANY subcritical sample schedule `n : ℕ → ℕ` eventually satisfying
`n p ≤ (p / 24) * log (p - 1)`, the algorithm-independent minimax exact-recovery error stays
eventually bounded below by `1 / 4` and therefore CANNOT tend to `0`. -/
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

/-- Embedded Task-1 target function on `ℕ × ℕ → ℕ` at modulus `max p 1`. -/
def embeddedTask1Target (p : ℕ) (π : Equiv.Perm (ZMod (max p 1))) (x : ℕ × ℕ) : ℕ :=
  (relabelTarget π ((x.1 : ZMod (max p 1)), (x.2 : ZMod (max p 1)))).val

/-- Concrete `Assumptions.Generative.Contexts.ScaleContext` instantiating the `p → ∞` modular
addition scaling family along `Filter.atTop`. -/
def task1ScaleContext (n : ℕ → ℕ)
    (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1))) :
    ScaleContext ℕ (ℕ × ℕ) ℕ ℕ where
  limitFilter := Filter.atTop
  paramSpace p := Equiv.Perm (ZMod (max p 1))
  stateSpace p := Equiv.Perm (ZMod (max p 1))
  instMeasState _ := ⊤
  sampleSize := n
  setting p :=
    letI : NeZero (max p 1) := ⟨by omega⟩
    letI : MeasurableSpace (Equiv.Perm (ZMod (max p 1))) := ⊤
    { population :=
        (uniformOn (Set.univ : Set (ZMod (max p 1) × ZMod (max p 1)))).map
          (fun q => (q.1.val, q.2.val))
      task := Kernel.deterministic (embeddedTask1Target p (πs p)) (measurable_of_countable _)
      sampling := (task1WoRLaw (max p 1) (πs p) (n p)).map
        (fun d i => (((d i).1.1.val, (d i).1.2.val), (d i).2.val))
      model := fun π x => embeddedTask1Target p π x
      algorithm :=
        { init := Measure.dirac (πs p)
          step := fun _ _ u => Measure.dirac u
          params := id }
      loss := fun o y => if o = y then 0 else 1 }

/-- **Theorem 4C (`ScaleContext` Sharp Phase Transition):**
the `task1ScaleContext` family has identically zero realizable `classRiskCurve` (tending to `0`
along `limitFilter = Filter.atTop`), while exact recovery undergoes a sharp `n / (p log p)` phase
transition: `task1WoRMinimaxErr → 0` above `8 * p * log (4 * p²)` and stays `≥ 1 / 4` below
`(p / 24) * log (p - 1)`. -/
theorem task1_scaleContext_phase_transition (n_sup n_sub : ℕ → ℕ)
    (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1)))
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n_sup p : ℝ) ∧ n_sup p ≤ p * p)
    (hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n_sub p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ)) :
    Filter.Tendsto (task1ScaleContext n_sup πs).classRiskCurve
        (task1ScaleContext n_sup πs).limitFilter (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sup p))
        (task1ScaleContext n_sup πs).limitFilter (nhds 0) ∧
      (∀ᶠ p : ℕ in (task1ScaleContext n_sub πs).limitFilter,
        ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n_sub p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sub p))
        (task1ScaleContext n_sub πs).limitFilter (nhds 0) := by
  have hcurve0 : ∀ p : ℕ, (task1ScaleContext n_sup πs).classRiskCurve p = 0 := by
    intro p
    refine le_antisymm ?_ zero_le
    let _ : MeasurableSpace ((task1ScaleContext n_sup πs).stateSpace p) :=
      (task1ScaleContext n_sup πs).instMeasState p
    calc (task1ScaleContext n_sup πs).classRiskCurve p
        ≤ ennRisk ((task1ScaleContext n_sup πs).setting p) (πs p) :=
          ennClassRisk_le_ennRisk _ (πs p)
      _ = 0 := by
          unfold ennRisk Setting.law dataLaw task1ScaleContext
          dsimp only
          rw [Measure.lintegral_compProd (measurable_of_countable _)]
          have hinner : ∀ x : ℕ × ℕ,
              ∫⁻ y, ENNReal.ofReal (if embeddedTask1Target p (πs p) x = y then 0 else 1)
                ∂Kernel.deterministic (embeddedTask1Target p (πs p))
                  (measurable_of_countable _) x = 0 := by
            intro x
            rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
            simp
          simp_rw [Setting.pointLoss, hinner]
          simp
  have hclass_tend : Filter.Tendsto (task1ScaleContext n_sup πs).classRiskCurve
      (task1ScaleContext n_sup πs).limitFilter (nhds 0) := by
    have hfun : (task1ScaleContext n_sup πs).classRiskCurve = fun _ => 0 := funext hcurve0
    rw [hfun]
    exact tendsto_const_nhds
  exact ⟨hclass_tend,
    (task1_scaling_law_supercritical_tendsto_zero n_sup hsuper).2,
    (task1_scaling_law_subcritical_lower_bound n_sub hsub).1,
    (task1_scaling_law_subcritical_lower_bound n_sub hsub).2⟩

end ScalingLaws

/-! ## Section 5: Transfer Learning & Low-Rank / Head Adaptation (`AdaptContext`) -/

section TransferAdaptation

/-- Hypothesis class for Task-2 head adaptation on top of a **gauge-fixed pretrained Stage-1
backbone supplying exact `π_in`**: only the output head permutation `π_out ∈ Equiv.Perm (ZMod q)`
is unknown.

**Important Gauge-Fixing Caveat:** Task-1 input-output equivalence alone only identifies `π_in` up
to the multiplicative unit group `(ZMod p)ˣ` of order `p - 1`, whereas Task 2's carry-seam
stabilizer has order `2` (`{±1}`), leaving `(p - 1) / 2` unit scalings unresolved by black-box
Task-1 supervision alone. This transfer class therefore explicitly assumes a gauge-fixed Stage-1
backbone supplying exact `π_in`. -/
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
  simp only [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_apply_apply, add_zero, hs] at hx
  exact hx

/-- **Theorem 5A (Adapted Hypothesis Class Cardinality & Compression Factor `p! / 2`):**
1. For any `q ≤ p`, `Nat.card (transferHypothesisClass p q π_in) = q.factorial`.
2. For primes `q < p`, `Nat.card (foldedHypothesisClass p q) = (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in)`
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
    · have hy : foldedModAdd p q (π_in.symm x.1, π_in.symm x.2) = y₁ :=
        (Finset.mem_filter.mp hx₁).2
      simpa [relabelFoldedTarget, hy] using hne₁
    · have hy : foldedModAdd p q (π_in.symm x.1, π_in.symm x.2) = y₂ :=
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

/-- **Theorem 5B (`p`-Independent Transfer Learning Exact-Recovery Sample Complexity):**
adapting ONLY the Stage-2 output head on top of a frozen pretrained Task-1 backbone `π_in` achieves
exact recovery with probability at least `1 - δ` under BOTH `Sampling.WithoutReplacement` AND
`Sampling.IID` at `n ≥ q * log (q! / δ)` (and in particular at `n ≥ q² * log (q / δ)` —
**completely independent of `p`**!). -/
theorem transfer_task1_to_task2_sample_complexity {p q n : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hsample : (q : ℝ) * Real.log ((q.factorial : ℝ) / δ) ≤ (n : ℝ)) :
    (∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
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

/-- Explicit `O(q² log (q / δ))` (`p`-independent) specialization of Theorem 5B. -/
theorem transfer_task1_to_task2_sample_complexity_sq {p q n : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ)) :
    (∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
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
`foldModMatrix p q π_in π_out : ZMod q → ZMod p → ℝ` has rank at most `q`. -/
theorem transfer_head_rank_le (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
          ModArithArchitectures.foldModMatrix p q π_in π_out y s))) ≤ q := by
  calc Module.finrank ℝ
          (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
            ModArithArchitectures.foldModMatrix p q π_in π_out y s)))
      ≤ Module.finrank ℝ (ZMod q → ℝ) := Submodule.finrank_le _
    _ = Fintype.card (ZMod q) := Module.finrank_pi ℝ
    _ = q := ZMod.card q

/-- Exact identity connecting `ModArithArchitectures.relabelFoldTarget` and
`FoldedModularAddition.relabelFoldedTarget`. -/
theorem relabelFoldTarget_eq_relabelFoldedTarget {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    ModArithArchitectures.relabelFoldTarget p q π_in π_out =
      relabelFoldedTarget π_in π_out := by
  funext ⟨a, b⟩
  rw [ModArithArchitectures.relabelFoldTarget_eq]
  rfl

/-- Concrete `Assumptions.Generative.Contexts.AdaptContext` for Transfer Learning from a frozen
pretrained Task-1 `QuadMLP` backbone (`fourierQuadMLP π_in`) to Task 2 via low-rank/sparse head
adaptation `ΔW : ZMod q → ZMod p → ℝ`. -/
def transferAdaptContext (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    AdaptContext (ZMod p × ZMod p) (ZMod q) (ZMod q → ℝ)
      ((ZMod p × ZMod p → ZMod p → ℝ) × (ZMod q → ZMod p → ℝ))
      (ZMod q → ZMod p → ℝ) Unit n where
  pretrainSetting :=
    { population := uniformOn Set.univ
      task := relabelFoldedTask π_in π_out
      sampling := foldedWithoutReplacementLaw p q π_in π_out n
      model := fun θ x y => ∑ s : ZMod p, θ.2 y s * θ.1 x s
      algorithm :=
        { init := Measure.dirac ()
          step := fun _ _ _ => Measure.dirac ()
          params := fun _ => (ModArithArchitectures.quadLogits
            (ModArithArchitectures.fourierQuadMLP π_in), fun _ _ => 0) }
      loss := fun logits y => if (∀ y' : ZMod q, y' ≠ y → logits y' < logits y) then 0 else 1 }
  combine := fun θ ΔW => (θ.1, fun y s => θ.2 y s + ΔW y s)
  zeroDelta := fun _ _ => 0
  combine_zero := fun θ => by
    rcases θ with ⟨bb, W⟩
    ext <;> simp
  adaptBudget :=
    {ΔW | ∃ σ_out : Equiv.Perm (ZMod q), ΔW = ModArithArchitectures.foldModMatrix p q π_in σ_out}
  pretrainParam := (ModArithArchitectures.quadLogits
    (ModArithArchitectures.fourierQuadMLP π_in), fun _ _ => 0)
  adaptLaw := dataLaw (uniformOn Set.univ) (relabelFoldedTask π_in π_out)

/-- **Exact `AdaptContext` Zero-Error Head Transfer:**
applying `δ* = foldModMatrix p q π_in π_out ∈ ctx.adaptBudget` leaves the pretrained Task-1
`QuadMLP` backbone completely frozen and reduces downstream Task-2 `adaptEnnRisk` from `1`
(at `zeroDelta`, for `q ≥ 2`) to exact `0`. -/
theorem transfer_adaptContext_zero_risk {p q : ℕ} [NeZero p] [NeZero q] (hq2 : 2 ≤ q)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    ModArithArchitectures.foldModMatrix p q π_in π_out ∈
        (transferAdaptContext p q π_in π_out n).adaptBudget ∧
      ((transferAdaptContext p q π_in π_out n).combine
          (transferAdaptContext p q π_in π_out n).pretrainParam
          (ModArithArchitectures.foldModMatrix p q π_in π_out)).1 =
        (transferAdaptContext p q π_in π_out n).pretrainParam.1 ∧
      (transferAdaptContext p q π_in π_out n).adaptEnnRisk
        (ModArithArchitectures.foldModMatrix p q π_in π_out) = 0 ∧
      (transferAdaptContext p q π_in π_out n).adaptEnnRisk
        (transferAdaptContext p q π_in π_out n).zeroDelta = 1 := by
  let ctx := transferAdaptContext p q π_in π_out n
  let δstar := ModArithArchitectures.foldModMatrix p q π_in π_out
  have hmem : δstar ∈ ctx.adaptBudget := ⟨π_out, rfl⟩
  have hfrozen : (ctx.combine ctx.pretrainParam δstar).1 = ctx.pretrainParam.1 := rfl
  have hhp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hrisk0 : ctx.adaptEnnRisk δstar = 0 := by
    unfold AdaptContext.adaptEnnRisk AdaptContext.adaptedModel ctx transferAdaptContext dataLaw
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod p × ZMod p,
        ∫⁻ y, ENNReal.ofReal
            (if ∀ y' : ZMod q, y' ≠ y →
                (∑ s : ZMod p, (0 + δstar y' s) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s) <
                (∑ s : ZMod p, (0 + δstar y s) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s)
              then 0 else 1)
          ∂(relabelFoldedTask π_in π_out x) = 0 := by
      intro ⟨a, b⟩
      rw [relabelFoldedTask_deterministic π_in π_out (a, b),
        lintegral_dirac' _ (measurable_of_countable _)]
      have hlogits : ∀ y : ZMod q,
          (∑ s : ZMod p, δstar y s *
            ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) (a, b) s) =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
        intro y
        have h := ModArithArchitectures.quadMLP_foldMod_exact π_in π_out a b y
        unfold ModArithArchitectures.foldModHead at h
        rw [relabelFoldTarget_eq_relabelFoldedTarget] at h
        exact h
      have harg : ∀ y' : ZMod q, y' ≠ relabelFoldedTarget π_in π_out (a, b) →
          (∑ s : ZMod p, δstar y' s *
            ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) (a, b) s) <
          (∑ s : ZMod p, δstar (relabelFoldedTarget π_in π_out (a, b)) s *
            ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) (a, b) s) := by
        intro y' hy'
        rw [hlogits y', hlogits (relabelFoldedTarget π_in π_out (a, b))]
        simp [hy', hhp_pos]
      simp only [zero_add]
      split_ifs
      exact ENNReal.ofReal_zero
    simp_rw [hinner]
    simp
  have hrisk1 : ctx.adaptEnnRisk ctx.zeroDelta = 1 := by
    unfold AdaptContext.adaptEnnRisk AdaptContext.adaptedModel ctx transferAdaptContext dataLaw
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod p × ZMod p,
        ∫⁻ y, ENNReal.ofReal
            (if ∀ y' : ZMod q, y' ≠ y →
                (∑ s : ZMod p, ((0 : ℝ) + 0) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s) <
                (∑ s : ZMod p, ((0 : ℝ) + 0) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s)
              then 0 else 1)
          ∂(relabelFoldedTask π_in π_out x) = 1 := by
      intro x
      rw [relabelFoldedTask_deterministic π_in π_out x,
        lintegral_dirac' _ (measurable_of_countable _)]
      have hlt1 : 1 < Fintype.card (ZMod q) := by rw [ZMod.card]; omega
      obtain ⟨y', hy'⟩ := Fintype.exists_ne_of_one_lt_card hlt1 (relabelFoldedTarget π_in π_out x)
      have hnot : ¬ ∀ y₁ : ZMod q, y₁ ≠ relabelFoldedTarget π_in π_out x → (0 : ℝ) < 0 :=
        fun hall => lt_irrefl (0 : ℝ) (hall y' hy')
      simp only [add_zero, zero_mul, Finset.sum_const_zero, hnot, ↓reduceIte, ENNReal.ofReal_one]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, one_mul]
  exact ⟨hmem, hfrozen, hrisk0, hrisk1⟩

/-- **Theorem 5C (Double Separation: Gauge-Fixed Transfer Learning vs. Training Task 2 from Scratch):**
**Explicit Gauge-Fixing Requirement:** requires a gauge-fixed pretrained Stage-1 backbone supplying
exact `π_in` (Task-1 input-output equivalence alone only identifies `π_in` up to `(ZMod p)ˣ` of
order `p - 1`, leaving `(p - 1) / 2` unit scalings for Task 2's order-2 carry-seam stabilizer).

For primes `q < p` (`17 ≤ p`), `0 < δ ≤ 1`, and ANY sample size `n` in the transfer-wins window
`q² * log (q / δ) ≤ n ≤ (p / 16) * log p` (with `n ≤ p²`), Transfer Learning (`AdaptContext`)
simultaneously achieves:
1. **Factor-`p` parameter savings & rank `≤ q`** (`p * q` adapted head params vs `p² * q` flat lookup);
2. **Factor-`p! / 2` hypothesis-class compression** (`q!` vs `(p! * q!) / 2`);
3. **Sample-complexity separation:** any Transfer ERM achieves exact-recovery error `≤ δ` under
   BOTH `WithoutReplacement` and `IID`, while EVERY from-scratch estimator suffers worst-case
   exact-recovery error `≥ 1 / 4` under BOTH `WithoutReplacement` and `IID`;
4. **Exact `AdaptContext` zero-risk transfer** (`adaptEnnRisk δ* = 0` vs `adaptEnnRisk zeroDelta = 1`). -/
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
    ((ModArithArchitectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
        (ModArithArchitectures.flatLookupCost p q).params) ∧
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
      ((transferAdaptContext p q π_in π_out n).adaptEnnRisk
          (ModArithArchitectures.foldModMatrix p q π_in π_out) = 0) := by
  have hparam : (ModArithArchitectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
      (ModArithArchitectures.flatLookupCost p q).params :=
    (ModArithArchitectures.compositional_vs_flat_param_bound (by omega)
      (Nat.succ_le_of_lt (NeZero.pos q)) π_in π_out).1
  have hcard := ((transfer_task1_to_task2_hypothesis_card hqp.le π_in).2.2 hp hq hqp).1
  have htr_bounds := transfer_task1_to_task2_sample_complexity_sq hqp.le π_in π_out hδ0 hδ1 hn_tr
  have herm_sub : ∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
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
  have hadapt := transfer_adaptContext_zero_risk hq.two_le π_in π_out n
  exact ⟨hparam, hcard, htr_wor, htr_iid, hsc_wor, hsc_iid, hadapt.2.2.1⟩

/-- **Sample-Complexity & Minimax-Error Separation Corollary (Gauge-Fixed Pretrained Stage-1
Backbone Supplying Exact `π_in`):**
requires a gauge-fixed pretrained Stage-1 backbone supplying exact `π_in` (Task-1 input-output
equivalence alone only identifies `π_in` up to `(ZMod p)ˣ` of order `p - 1`, leaving `(p - 1) / 2`
unit scalings for Task 2's order-2 carry-seam stabilizer).

Leads directly with the statistical error separation (without `CostVector.params`) for every
`n` in `q² * log (q / δ) ≤ n ≤ (p / 16) * log p`:
1. Transfer ERM achieves exact-recovery error `≤ δ` under BOTH `WithoutReplacement` and `IID`,
2. EVERY from-scratch estimator suffers worst-case minimax error `≥ 1 / 4` under BOTH
   `WithoutReplacement` and `IID`. -/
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

/-- **Asymptotically Unbounded Sample-Complexity Separation (Gauge-Fixed Stage-1 Backbone Supplying
Exact `π_in`):**
under the gauge-fixed Stage-1 backbone setting of `transfer_beats_scratch_task2` (explicitly
requiring exact `π_in`, since Task-1 input-output equivalence alone only identifies `π_in` up to
`(ZMod p)ˣ` of order `p - 1`, leaving `(p - 1) / 2` unit scalings for Task 2's order-2 carry-seam
stabilizer), for any fixed output modulus `m ≥ 2`, any confidence `0 < δ ≤ 1`, and ANY separation
factor `M : ℝ`, eventually as `p → ∞` the from-scratch lower-bound sample threshold
`(p / 16) * log p` exceeds `M` times the `p`-independent transfer sample complexity
`m² * log (m / δ)`. -/
theorem transfer_beats_scratch_unbounded_ratio (m : ℕ) (hm : 2 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℝ) :
    ∀ᶠ p : ℕ in Filter.atTop,
      M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ)) <
        (p : ℝ) / 16 * Real.log (p : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_m_nn : 0 ≤ Real.log ((m : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      linarith))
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

end OpenTheory.Instances.ModArith.ExpandedAssumptions
