import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.UniformOn

/-!
# Hypergeometric without-replacement sampling and falling-factorial bounds

Pure Layer 1 probability and combinatorics infrastructure for finite-space without-replacement
sampling (`uniformOn {x : Fin n → X | Function.Injective x}` and its kernel-labelled law):

* **Two-sided falling-factorial bounds:**
  - `descFactorial_div_le_pow`: `((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) ≤ (1 - k / N) ^ n`;
  - `pow_one_sub_le_exp` & `descFactorial_div_le_exp`: exponential upper bound `≤ Real.exp (-n * k / N)`;
  - `descFactorial_div_ge_one_sub`: exact linear lower bound `1 - n * k / N ≤ ((N - k).descFactorial n) / (N.descFactorial n)`.
* **Measure-theoretic soundness:**
  - `injective_fin_nonempty_of_le_card`, `isProbabilityMeasure_labelledKernel`,
    `isProbabilityMeasure_uniformOn_injective`, `isProbabilityMeasure_withoutReplacementLaw_of_le`,
    and `isProbabilityMeasure_withoutReplacementLaw`;
  - `labelledKernel_deterministic_eq_dirac` and `withoutReplacementLaw_deterministic_eq_map`.
* **Exact hypergeometric avoidance probabilities:**
  - `card_injective_fin`, `card_injective_fin_avoid`, `uniformOn_injective_avoid_eq`,
    `uniformOn_injective_avoid_le_pow`, `uniformOn_injective_avoid_le_exp`, and
    `uniformOn_injective_avoid_ge_one_sub`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Foundations.Probability.Hypergeometric

/-! ## Falling-factorial concentration inequalities -/

/-- The falling-factorial without-replacement survival ratio is bounded above by the
corresponding IID power `(1 - k / N) ^ n`. -/
theorem descFactorial_div_le_pow {N k n : ℕ} (hN : 0 < N) (hk : k ≤ N) (hn : n ≤ N) :
    ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) ≤
      (1 - (k : ℝ) / (N : ℝ)) ^ n := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbase : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNR]
    exact Nat.cast_le.mpr hk
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hn
    have ih' := ih hm
    have hNdesc_pos : (0 : ℝ) < (N.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hn))
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, pow_succ']
    by_cases hmk : m < N - k
    · have hfac : ((N - k - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) ≤ 1 - (k : ℝ) / (N : ℝ) := by
        rw [div_le_iff₀ hNm_pos]
        have h1 : ((N - k - m : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hmk), Nat.cast_sub hk]
        have h2 : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm
        rw [h1, h2]
        have hmul : (1 - (k : ℝ) / (N : ℝ)) * ((N : ℝ) - (m : ℝ)) =
            (N : ℝ) - (k : ℝ) - (m : ℝ) + ((k : ℝ) * (m : ℝ)) / (N : ℝ) := by
          field_simp [hNR.ne']
          ring
        rw [hmul]
        have hnonneg : 0 ≤ ((k : ℝ) * (m : ℝ)) / (N : ℝ) := by positivity
        linarith
      exact mul_le_mul hfac ih' (by positivity) hbase
    · have hzero : N - k - m = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hmk)
      rw [hzero, Nat.cast_zero, zero_div, zero_mul]
      exact mul_nonneg hbase (pow_nonneg hbase m)

/-- Elementary exponential upper bound `(1 - x) ^ n ≤ Real.exp (-n * x)` for `x ≤ 1`. -/
theorem pow_one_sub_le_exp {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  calc (1 - x) ^ n ≤ (Real.exp (-x)) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp ((n : ℝ) * (-x)) := (Real.exp_nat_mul (-x) n).symm
    _ = Real.exp (-(n : ℝ) * x) := by ring_nf

/-- Exponential upper bound on the without-replacement falling-factorial ratio. -/
theorem descFactorial_div_le_exp {N k n : ℕ} (hN : 0 < N) (hk : k ≤ N) (hn : n ≤ N) :
    ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) ≤
      Real.exp (-(n : ℝ) * ((k : ℝ) / (N : ℝ))) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hle1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr (Nat.cast_le.mpr hk)
  exact (descFactorial_div_le_pow hN hk hn).trans (pow_one_sub_le_exp hle1 n)

/-- **Exact linear lower bound on falling-factorial avoidance:** for `n ≤ N` and `k ≤ N`,
`1 - n * k / N ≤ ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ)`. -/
theorem descFactorial_div_ge_one_sub {N k n : ℕ} (hN : 0 < N) (hk : k ≤ N) (hn : n ≤ N) :
    1 - (n : ℝ) * (k : ℝ) / (N : ℝ) ≤
      ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) := by
  have hstep : ∀ m j : ℕ, (m + 1).descFactorial (j + 1) =
      m.descFactorial (j + 1) + (j + 1) * m.descFactorial j := by
    intro m j
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    by_cases hjm : j ≤ m
    · have h1 : m - j + (j + 1) = m + 1 := by omega
      calc (m + 1) * m.descFactorial j
          = (m - j + (j + 1)) * m.descFactorial j := by rw [h1]
        _ = (m - j) * m.descFactorial j + (j + 1) * m.descFactorial j := by ring
    · have h0 : m.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  have hden_pos : (0 : ℝ) < (N.descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  induction k with
  | zero =>
    simp [div_self hden_pos.ne']
  | succ j ih =>
    have hj : j ≤ N := Nat.le_of_succ_le hk
    have ih' := ih hj
    cases n with
    | zero =>
      simp
    | succ r =>
      have hNm : N - j = (N - (j + 1)) + 1 := by omega
      have hN1 : N = (N - 1) + 1 := by omega
      have hdiff_nat : (N - j).descFactorial (r + 1) =
          (N - (j + 1)).descFactorial (r + 1) + (r + 1) * (N - (j + 1)).descFactorial r := by
        rw [hNm]; exact hstep (N - (j + 1)) r
      have hNdesc_eq : N.descFactorial (r + 1) = N * (N - 1).descFactorial r := by
        conv_lhs => rw [hN1]
        rw [Nat.succ_descFactorial_succ, ← hN1]
      have hmono : (N - (j + 1)).descFactorial r ≤ (N - 1).descFactorial r :=
        Nat.descFactorial_le r (by omega)
      have hN1_pos : (0 : ℝ) < ((N - 1).descFactorial r : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      have hfrac_le : ((r + 1 : ℕ) : ℝ) * ((N - (j + 1)).descFactorial r : ℝ) /
          (N.descFactorial (r + 1) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [hNdesc_eq, Nat.cast_mul, div_le_div_iff₀ (mul_pos hNR hN1_pos) hNR]
        have hmonoR : ((N - (j + 1)).descFactorial r : ℝ) ≤ ((N - 1).descFactorial r : ℝ) := by
          exact_mod_cast hmono
        calc ((r + 1 : ℕ) : ℝ) * ((N - (j + 1)).descFactorial r : ℝ) * (N : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ) * ((N - 1).descFactorial r : ℝ) * (N : ℝ) := by gcongr
          _ = ((r + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N - 1).descFactorial r : ℝ)) := by ring
      have hsplit : ((N - j).descFactorial (r + 1) : ℝ) / (N.descFactorial (r + 1) : ℝ) =
          ((N - (j + 1)).descFactorial (r + 1) : ℝ) / (N.descFactorial (r + 1) : ℝ) +
          ((r + 1 : ℕ) : ℝ) * ((N - (j + 1)).descFactorial r : ℝ) /
            (N.descFactorial (r + 1) : ℝ) := by
        rw [hdiff_nat, Nat.cast_add, Nat.cast_mul, add_div]
      have hcast_j : ((r + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ) + ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by
        push_cast; ring
      rw [hcast_j]
      linarith

/-! ## Probability-measure soundness for without-replacement sampling -/

section Probability

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Whenever `n ≤ Fintype.card X`, the set of injective maps `Fin n → X` is nonempty. -/
theorem injective_fin_nonempty_of_le_card {n : ℕ} (hn : n ≤ Fintype.card X) :
    ({x : Fin n → X | Function.Injective x}).Nonempty := by
  have hpos : 0 < Fintype.card (Fin n ↪ X) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr hn
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨e, e.injective⟩

/-- Labelling a fixed design `x : Fin n → X` independently through a kernel `κ : Kernel X Y`.
Definitionally equal to `Assumptions.World.Sampling.labelled` and `Assumptions.Sampling.labelled`. -/
def labelledKernel {n : ℕ} (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X) :
    Measure (Fin n → X × Y) :=
  Measure.pi fun i => (κ (x i)).map (Prod.mk (x i))

/-- Canonical without-replacement sample law on a finite input space `X`: draw an injective
`n`-tuple uniformly at random and label each coordinate independently via `κ`. -/
def withoutReplacementLaw (κ : Kernel X Y) [IsFiniteKernel κ] (n : ℕ) :
    Measure (Fin n → X × Y) :=
  (uniformOn {x : Fin n → X | Function.Injective x}).bind (labelledKernel κ)

omit [Fintype X] [MeasurableSingletonClass X] in
/-- Every fixed-design labelling under a Markov kernel is a probability measure. -/
theorem isProbabilityMeasure_labelledKernel {n : ℕ} (κ : Kernel X Y) [IsMarkovKernel κ]
    (x : Fin n → X) : IsProbabilityMeasure (labelledKernel κ x) := by
  unfold labelledKernel
  have hcoord : ∀ i : Fin n, IsProbabilityMeasure ((κ (x i)).map (Prod.mk (x i))) := fun i =>
    ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  infer_instance

/-- The uniform law over injective `n`-tuples in a finite space `X` is a probability measure
whenever `n ≤ Fintype.card X`. -/
theorem isProbabilityMeasure_uniformOn_injective {n : ℕ} (hn : n ≤ Fintype.card X) :
    IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
  isProbabilityMeasure_uniformOn' (Set.toFinite _)
    (injective_fin_nonempty_of_le_card hn) (Set.toFinite _).measurableSet

/-- `withoutReplacementLaw κ n` is a genuine probability measure whenever `n ≤ |X|` and `κ`
is a Markov kernel. -/
theorem isProbabilityMeasure_withoutReplacementLaw_of_le {n : ℕ} (hn : n ≤ Fintype.card X)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure (withoutReplacementLaw κ n) := by
  have : IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn_injective hn
  refine ⟨?_⟩
  unfold withoutReplacementLaw
  rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  have h1 : ∀ x : Fin n → X, labelledKernel κ x Set.univ = 1 := fun x =>
    @measure_univ _ _ (labelledKernel κ x) (isProbabilityMeasure_labelledKernel κ x)
  simp_rw [h1]
  simp

/-- `withoutReplacementLaw κ n` is a probability measure under `1 ≤ n ≤ Fintype.card X`. -/
theorem isProbabilityMeasure_withoutReplacementLaw {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure (withoutReplacementLaw κ n) := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le hn1 hn
  have _ : Nonempty X := Fintype.card_pos_iff.mp hX
  exact isProbabilityMeasure_withoutReplacementLaw_of_le hn κ

omit [Fintype X] [MeasurableSingletonClass X] in
/-- For a deterministic kernel `κ x = Measure.dirac (fstar x)`, `labelledKernel κ x` is the
Dirac mass at `i ↦ (x i, fstar (x i))`. -/
theorem labelledKernel_deterministic_eq_dirac {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {fstar : X → Y} (hf : ∀ x, κ x = Measure.dirac (fstar x)) (x : Fin n → X) :
    labelledKernel κ x = Measure.dirac (fun i => (x i, fstar (x i))) := by
  unfold labelledKernel
  have hcoord : ∀ i : Fin n,
      (κ (x i)).map (Prod.mk (x i)) = Measure.dirac (x i, fstar (x i)) := by
    intro i
    rw [hf (x i), Measure.map_dirac' (f := Prod.mk (x i)) measurable_prodMk_left]
  simp_rw [hcoord]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (.univ_pi hs)]
  simp only [Set.indicator_apply, Set.mem_univ_pi, Pi.one_apply]
  by_cases hmem : ∀ i : Fin n, (x i, fstar (x i)) ∈ s i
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

/-- Under a deterministic kernel `κ x = Measure.dirac (fstar x)`, without-replacement sampling is
the pushforward of uniform injective `n`-tuples along `x ↦ (i ↦ (x i, fstar (x i)))`. -/
theorem withoutReplacementLaw_deterministic_eq_map {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {fstar : X → Y} (hf : ∀ x, κ x = Measure.dirac (fstar x)) :
    withoutReplacementLaw κ n =
      (uniformOn {x : Fin n → X | Function.Injective x}).map
        (fun x i => (x i, fstar (x i))) := by
  unfold withoutReplacementLaw
  have hfun : (labelledKernel κ : (Fin n → X) → Measure (Fin n → X × Y)) =
      fun x => Measure.dirac (fun i => (x i, fstar (x i))) := by
    funext x
    exact labelledKernel_deterministic_eq_dirac hf x
  rw [hfun]
  ext A hA
  rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable,
    Measure.map_apply (measurable_of_countable _) hA]
  have hdirac : ∀ x : Fin n → X,
      Measure.dirac (fun i => (x i, fstar (x i))) A =
        ((fun x i => (x i, fstar (x i))) ⁻¹' A).indicator 1 x := by
    intro x
    rw [Measure.dirac_apply' _ hA]
    rfl
  simp_rw [hdirac]
  rw [lintegral_indicator_one (measurable_of_countable _ hA)]

/-! ## Exact hypergeometric falling-factorial probabilities -/

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Exact count of injective maps `Fin n → X`: `(Fintype.card X).descFactorial n`. -/
theorem card_injective_fin (n : ℕ) :
    (Finset.univ.filter (fun x : Fin n → X => Function.Injective x)).card =
      (Fintype.card X).descFactorial n := by
  have heq : Fintype.card {x : Fin n → X // Function.Injective x} =
      Fintype.card (Fin n ↪ X) :=
    Fintype.card_congr
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun f => ⟨f.1, f.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, heq, Fintype.card_embedding_eq, Fintype.card_fin]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Exact count of injective maps `Fin n → X` avoiding a subset `E : Finset X`:
`(Fintype.card X - E.card).descFactorial n`. -/
theorem card_injective_fin_avoid (n : ℕ) (E : Finset X) :
    (Finset.univ.filter (fun x : Fin n → X => Function.Injective x ∧ ∀ i, x i ∉ E)).card =
      (Fintype.card X - E.card).descFactorial n := by
  have heq : Fintype.card {x : Fin n → X // Function.Injective x ∧ ∀ i, x i ∉ E} =
      Fintype.card (Fin n ↪ {a : X // a ∉ E}) :=
    Fintype.card_congr
      { toFun := fun x =>
          ⟨fun i => ⟨x.1 i, x.2.2 i⟩, fun i j hij => x.2.1 (congrArg Subtype.val hij)⟩
        invFun := fun f =>
          ⟨fun i => (f i).1, ⟨fun i j hij => f.injective (Subtype.ext hij), fun i => (f i).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsubcard : Fintype.card {a : X // a ∉ E} = Fintype.card X - E.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← Fintype.card_subtype, heq, Fintype.card_embedding_eq, Fintype.card_fin, hsubcard]

/-- **Exact hypergeometric survival probability:** under uniformly random injective sampling of
size `n ≤ |X|`, the probability of avoiding a subset `E : Finset X` is
`((|X| - |E|).descFactorial n : ℝ) / (|X|.descFactorial n : ℝ)`. -/
theorem uniformOn_injective_avoid_eq {n : ℕ} (hn : n ≤ Fintype.card X) (E : Finset X) :
    uniformOn {x : Fin n → X | Function.Injective x} {x | ∀ i, x i ∉ E} =
      ENNReal.ofReal
        (((Fintype.card X - E.card).descFactorial n : ℝ) /
          ((Fintype.card X).descFactorial n : ℝ)) := by
  let S_inj : Finset (Fin n → X) := Finset.univ.filter (fun x => Function.Injective x)
  let S_avoid : Finset (Fin n → X) :=
    Finset.univ.filter (fun x => Function.Injective x ∧ ∀ i, x i ∉ E)
  have hS_inj : {x : Fin n → X | Function.Injective x} = (S_inj : Set (Fin n → X)) := by
    ext x; simp [S_inj]
  have hS_inter :
      {x : Fin n → X | Function.Injective x} ∩ {x : Fin n → X | ∀ i, x i ∉ E} =
        (S_avoid : Set (Fin n → X)) := by
    ext x; simp [S_avoid]
  have hden_pos : (0 : ℝ) < ((Fintype.card X).descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  rw [uniformOn, cond_apply (Set.toFinite _).measurableSet, hS_inter, hS_inj,
    Measure.count_apply_finset, Measure.count_apply_finset]
  have hnum : S_avoid.card = (Fintype.card X - E.card).descFactorial n :=
    card_injective_fin_avoid n E
  have hden : S_inj.card = (Fintype.card X).descFactorial n := card_injective_fin n
  rw [hnum, hden, ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

/-- Without-replacement survival probability is bounded by the IID power `(1 - |E| / |X|) ^ n`. -/
theorem uniformOn_injective_avoid_le_pow {n : ℕ} (hX : 0 < Fintype.card X)
    (hn : n ≤ Fintype.card X) (E : Finset X) :
    uniformOn {x : Fin n → X | Function.Injective x} {x | ∀ i, x i ∉ E} ≤
      ENNReal.ofReal ((1 - (E.card : ℝ) / (Fintype.card X : ℝ)) ^ n) := by
  rw [uniformOn_injective_avoid_eq hn E]
  exact ENNReal.ofReal_le_ofReal (descFactorial_div_le_pow hX (Finset.card_le_univ E) hn)

/-- Without-replacement survival probability is bounded by `Real.exp (-n * |E| / |X|)`. -/
theorem uniformOn_injective_avoid_le_exp {n : ℕ} (hX : 0 < Fintype.card X)
    (hn : n ≤ Fintype.card X) (E : Finset X) :
    uniformOn {x : Fin n → X | Function.Injective x} {x | ∀ i, x i ∉ E} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ((E.card : ℝ) / (Fintype.card X : ℝ)))) := by
  rw [uniformOn_injective_avoid_eq hn E]
  exact ENNReal.ofReal_le_ofReal (descFactorial_div_le_exp hX (Finset.card_le_univ E) hn)

/-- Without-replacement survival probability is bounded below by `1 - n * |E| / |X|`. -/
theorem uniformOn_injective_avoid_ge_one_sub {n : ℕ} (hX : 0 < Fintype.card X)
    (hn : n ≤ Fintype.card X) (E : Finset X) :
    ENNReal.ofReal (1 - (n : ℝ) * (E.card : ℝ) / (Fintype.card X : ℝ)) ≤
      uniformOn {x : Fin n → X | Function.Injective x} {x | ∀ i, x i ∉ E} := by
  rw [uniformOn_injective_avoid_eq hn E]
  exact ENNReal.ofReal_le_ofReal (descFactorial_div_ge_one_sub hX (Finset.card_le_univ E) hn)

end Probability

end OpenTheory.Foundations.Probability.Hypergeometric
