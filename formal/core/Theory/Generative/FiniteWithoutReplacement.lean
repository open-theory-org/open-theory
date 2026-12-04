import Assumptions.Generative.WellPosed
import Assumptions.Objective
import Assumptions.Population
import Assumptions.Sampling
import Assumptions.Task
import Theory.Regions.ZeroOne
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic

/-! # Finite-class uniform generalization under without-replacement sampling (`M3-A2`)

Provides reusable probability and concentration lemmas for `Assumptions.Sampling.WithoutReplacement`
on any finite input space `X`:

* `isProbabilityMeasure_withoutReplacement`: proves `IsProbabilityMeasure S` whenever
  `1 ≤ n ≤ Fintype.card X`, `[Fintype X]`, `[MeasurableSingletonClass X]`, and `[IsMarkovKernel κ]`.
* `uniformOn_injective_avoid_eq`: exact hypergeometric falling-factorial probability
  `((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ)` that a uniformly random injective
  sample of size `n` avoids a bad subset `E : Finset X` of size `k`.
* `descFactorial_div_le_pow` and `descFactorial_div_le_exp`: proves the without-replacement
  survival probability is at most `(1 - k / N) ^ n ≤ Real.exp (- n * k / N)`, strictly tighter
  than IID sampling.
* `withoutReplacement_finite_class_zero_empRisk_bound` and `withoutReplacement_setting_finite_class_bound`:
  reusable uniform finite-class generalization bounds under deterministic tasks and `0-1` loss,
  plus `withoutReplacement_stratified_union_bound` for distance-stratified analyses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Generative.FiniteWithoutReplacement

open OpenTheory.Assumptions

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

/-- Elementary exponential upper bound `(1 - x) ^ n ≤ Real.exp (- n * x)` for `0 ≤ x ≤ 1`. -/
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

/-! ## Probability-measure soundness for `Sampling.WithoutReplacement` -/

section Probability

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

omit [Fintype X] [MeasurableSingletonClass X] in
/-- Every fixed-design labelling under a Markov kernel is a probability measure. -/
theorem isProbabilityMeasure_labelled {n : ℕ} (κ : Kernel X Y) [IsMarkovKernel κ]
    (x : Fin n → X) : IsProbabilityMeasure (Sampling.labelled κ x) := by
  unfold Sampling.labelled
  have hcoord : ∀ i : Fin n, IsProbabilityMeasure ((κ (x i)).map (Prod.mk (x i))) := fun i =>
    ⟨by rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  infer_instance

/-- The uniform law over injective `n`-tuples in a finite space `X` is a probability measure
whenever `n ≤ Fintype.card X`. -/
theorem isProbabilityMeasure_uniformOn_injective {n : ℕ} (hn : n ≤ Fintype.card X) :
    IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
  isProbabilityMeasure_uniformOn' (Set.toFinite _)
    (OpenTheory.Generative.injective_fin_nonempty_of_le_card hn) (Set.toFinite _).measurableSet

/-- `Sampling.WithoutReplacement` defines a genuine probability measure whenever `n ≤ |X|`
and the task kernel is Markov (`M3-A2`). -/
theorem isProbabilityMeasure_withoutReplacement_of_le {n : ℕ} (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : Measure (Fin n → X × Y)}
    (hS : Sampling.WithoutReplacement κ S) : IsProbabilityMeasure S := by
  have : IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn_injective hn
  refine ⟨?_⟩
  unfold Sampling.WithoutReplacement at hS
  rw [hS, Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  have h1 : ∀ x : Fin n → X, Sampling.labelled κ x Set.univ = 1 := fun x =>
    @measure_univ _ _ (Sampling.labelled κ x) (isProbabilityMeasure_labelled κ x)
  simp_rw [h1]
  simp

/-- `Sampling.WithoutReplacement` defines a probability measure under `1 ≤ n ≤ Fintype.card X`
(`M3-A2`). -/
theorem isProbabilityMeasure_withoutReplacement {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : Measure (Fin n → X × Y)}
    (hS : Sampling.WithoutReplacement κ S) : IsProbabilityMeasure S := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le hn1 hn
  have _ : Nonempty X := Fintype.card_pos_iff.mp hX
  exact isProbabilityMeasure_withoutReplacement_of_le hn hS

omit [Fintype X] [MeasurableSingletonClass X] in
/-- For a deterministic task `κ` with target `fstar`, `Sampling.labelled κ x` is the Dirac mass
at `i ↦ (x i, fstar (x i))`. -/
theorem labelled_deterministic_eq_dirac {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {fstar : X → Y} (hf : Task.Deterministic κ fstar) (x : Fin n → X) :
    Sampling.labelled κ x = Measure.dirac (fun i => (x i, fstar (x i))) := by
  unfold Sampling.labelled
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

/-- Under a deterministic task, without-replacement sampling is the pushforward of uniform
injective `n`-tuples along `x ↦ (i ↦ (x i, fstar (x i)))`. -/
theorem withoutReplacement_deterministic_eq_map {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {fstar : X → Y} (hf : Task.Deterministic κ fstar) {S : Measure (Fin n → X × Y)}
    (hS : Sampling.WithoutReplacement κ S) :
    S = (uniformOn {x : Fin n → X | Function.Injective x}).map
      (fun x i => (x i, fstar (x i))) := by
  unfold Sampling.WithoutReplacement at hS
  rw [hS]
  have hfun : (Sampling.labelled κ : (Fin n → X) → Measure (Fin n → X × Y)) =
      fun x => Measure.dirac (fun i => (x i, fstar (x i))) := by
    funext x
    exact labelled_deterministic_eq_dirac hf x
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

/-- **Exact hypergeometric survival probability (`M3-A2`):** under uniformly random injective
sampling of size `n ≤ |X|`, the probability of avoiding a subset `E : Finset X` is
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

/-- Without-replacement survival probability is bounded by `Real.exp (- n * |E| / |X|)`. -/
theorem uniformOn_injective_avoid_le_exp {n : ℕ} (hX : 0 < Fintype.card X)
    (hn : n ≤ Fintype.card X) (E : Finset X) :
    uniformOn {x : Fin n → X | Function.Injective x} {x | ∀ i, x i ∉ E} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * ((E.card : ℝ) / (Fintype.card X : ℝ)))) := by
  rw [uniformOn_injective_avoid_eq hn E]
  exact ENNReal.ofReal_le_ofReal (descFactorial_div_le_exp hX (Finset.card_le_univ E) hn)

/-! ## Finite-class without-replacement uniform generalization bounds -/

/-- The finite set of inputs where two functions `h, f : X → Y` disagree. -/
def disagreeSet (h f : X → Y) : Finset X :=
  Finset.univ.filter (fun x => h x ≠ f x)

/-- Number of inputs where `h` and `f` disagree. -/
def disagreeCount (h f : X → Y) : ℕ :=
  (disagreeSet h f).card

/-- Fraction of inputs where `h` and `f` disagree (population `0-1` risk under uniform `P_X`). -/
def disagreeFrac (h f : X → Y) : ℝ :=
  (disagreeCount h f : ℝ) / (Fintype.card X : ℝ)

omit [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] in
theorem disagreeCount_le_card (h f : X → Y) : disagreeCount h f ≤ Fintype.card X :=
  Finset.card_le_univ _

omit [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] in
theorem disagreeFrac_nonneg (h f : X → Y) : 0 ≤ disagreeFrac h f := by
  unfold disagreeFrac
  positivity

omit [MeasurableSpace Y] in
theorem taskDist_uniformOn_eq_disagreeFrac (h f : X → Y) :
    taskDist (uniformOn (Set.univ : Set X)) h f = ENNReal.ofReal (disagreeFrac h f) := by
  have hset : {x : X | h x ≠ f x} = (disagreeSet h f : Set X) := by
    ext x; simp [disagreeSet]
  rw [taskDist, uniformOn_univ, hset, Measure.count_apply_finset]
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · have hzero : (disagreeSet h f).card = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ disagreeCount_le_card h f)
    simp [disagreeFrac, disagreeCount, hzero, h0]
  · rw [disagreeFrac, disagreeCount, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hpos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Measurability of the zero-empirical-error event `{d | ∀ i, h (d i).1 = (d i).2}` on any
finite input space `X` with `[MeasurableSingletonClass X]` and `[MeasurableSingletonClass Y]`. -/
theorem measurableSet_zero_empRisk [MeasurableSingletonClass Y] {n : ℕ} (h : X → Y) :
    MeasurableSet {d : Fin n → X × Y | ∀ i, h (d i).1 = (d i).2} := by
  have heq : {d : Fin n → X × Y | ∀ i, h (d i).1 = (d i).2} =
      ⋂ i : Fin n, ⋃ x : X, (fun d : Fin n → X × Y => d i) ⁻¹' ({x} ×ˢ {h x}) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hd i
      exact ⟨(d i).1, rfl, (hd i).symm⟩
    · intro hd i
      obtain ⟨x, hx1, hx2⟩ := hd i
      rw [hx1, hx2]
  rw [heq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun x => ?_
  exact measurable_pi_apply i ((measurableSet_singleton x).prod (measurableSet_singleton (h x)))

/-- Exact probability that a fixed hypothesis `h` has zero empirical error on a deterministic
without-replacement sample of size `n ≤ |X|`. -/
theorem withoutReplacement_zero_empRisk_eq [MeasurableSingletonClass Y] {n : ℕ}
    (hn : n ≤ Fintype.card X) {κ : Kernel X Y} [IsFiniteKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar) {S : Measure (Fin n → X × Y)}
    (hS : Sampling.WithoutReplacement κ S) (h : X → Y) :
    S {d | ∀ i, h (d i).1 = (d i).2} =
      ENNReal.ofReal
        (((Fintype.card X - disagreeCount h fstar).descFactorial n : ℝ) /
          ((Fintype.card X).descFactorial n : ℝ)) := by
  rw [withoutReplacement_deterministic_eq_map hf hS,
    Measure.map_apply (measurable_of_countable _) (measurableSet_zero_empRisk h)]
  have hpre : (fun x : Fin n → X => fun i => (x i, fstar (x i))) ⁻¹'
        {d : Fin n → X × Y | ∀ i, h (d i).1 = (d i).2} =
      {x : Fin n → X | ∀ i, x i ∉ disagreeSet h fstar} := by
    ext x
    simp [disagreeSet]
  rw [hpre]
  exact uniformOn_injective_avoid_eq hn (disagreeSet h fstar)

/-- Exponential upper bound for a single hypothesis under without-replacement sampling. -/
theorem withoutReplacement_zero_empRisk_le_exp [MeasurableSingletonClass Y] {n : ℕ}
    (hX : 0 < Fintype.card X) (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsFiniteKernel κ] {fstar : X → Y} (hf : Task.Deterministic κ fstar)
    {S : Measure (Fin n → X × Y)} (hS : Sampling.WithoutReplacement κ S) (h : X → Y) :
    S {d | ∀ i, h (d i).1 = (d i).2} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * disagreeFrac h fstar)) := by
  rw [withoutReplacement_zero_empRisk_eq hn hf hS h]
  exact ENNReal.ofReal_le_ofReal
    (descFactorial_div_le_exp hX (disagreeCount_le_card h fstar) hn)

/-- **Stratified union bound under without-replacement sampling:** bounds the probability that
any incorrect hypothesis `h ∈ H` (`h ≠ fstar`) achieves zero empirical error by the exact sum
of hypergeometric falling-factorial survival probabilities. -/
theorem withoutReplacement_stratified_union_bound [MeasurableSingletonClass Y] {n : ℕ}
    (hn : n ≤ Fintype.card X) {κ : Kernel X Y} [IsFiniteKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar) {S : Measure (Fin n → X × Y)}
    (hS : Sampling.WithoutReplacement κ S) (H : Finset (X → Y)) :
    S {d | ∃ h ∈ H, h ≠ fstar ∧ ∀ i, h (d i).1 = (d i).2} ≤
      ∑ h ∈ H.filter (fun h => h ≠ fstar),
        ENNReal.ofReal
          (((Fintype.card X - disagreeCount h fstar).descFactorial n : ℝ) /
            ((Fintype.card X).descFactorial n : ℝ)) := by
  have hsub : {d : Fin n → X × Y | ∃ h ∈ H, h ≠ fstar ∧ ∀ i, h (d i).1 = (d i).2} ⊆
      ⋃ h ∈ H.filter (fun h => h ≠ fstar), {d : Fin n → X × Y | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hne, hfit⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hne⟩) hfit
  calc S {d | ∃ h ∈ H, h ≠ fstar ∧ ∀ i, h (d i).1 = (d i).2}
      ≤ S (⋃ h ∈ H.filter (fun h => h ≠ fstar), {d | ∀ i, h (d i).1 = (d i).2}) :=
        measure_mono hsub
    _ ≤ ∑ h ∈ H.filter (fun h => h ≠ fstar), S {d | ∀ i, h (d i).1 = (d i).2} :=
        measure_biUnion_finset_le _ _
    _ = ∑ h ∈ H.filter (fun h => h ≠ fstar),
          ENNReal.ofReal
            (((Fintype.card X - disagreeCount h fstar).descFactorial n : ℝ) /
              ((Fintype.card X).descFactorial n : ℝ)) := by
        refine Finset.sum_congr rfl fun h _ => withoutReplacement_zero_empRisk_eq hn hf hS h

/-- **Reusable finite-class without-replacement uniform generalization bound (`M3-A2`):**
for any finite class `H : Finset (X → Y)`, deterministic realizable target `fstar`, `0 < ε`,
and `1 ≤ n ≤ Fintype.card X`,
`Pr_{S ~ WithoutReplacement}[∃ h ∈ H, (∀ i, h (S i).1 = (S i).2) ∧ disagreeFrac h fstar > ε]`
`≤ |H| * exp (- n * ε)`. -/
theorem withoutReplacement_finite_class_zero_empRisk_bound [MeasurableSingletonClass Y] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsFiniteKernel κ] {fstar : X → Y} (hf : Task.Deterministic κ fstar)
    {S : Measure (Fin n → X × Y)} (hS : Sampling.WithoutReplacement κ S)
    (H : Finset (X → Y)) {ε : ℝ} (hε : 0 < ε) :
    S {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} ≤
      ENNReal.ofReal ((H.card : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  have hε0 : 0 ≤ ε := hε.le
  let Hbad : Finset (X → Y) := H.filter (fun h => ε < disagreeFrac h fstar)
  have hsub :
      {d : Fin n → X × Y | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} ⊆
        ⋃ h ∈ Hbad, {d : Fin n → X × Y | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hfit, hbad⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hbad⟩) hfit
  calc S {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar}
      ≤ S (⋃ h ∈ Hbad, {d | ∀ i, h (d i).1 = (d i).2}) := measure_mono hsub
    _ ≤ ∑ h ∈ Hbad, S {d | ∀ i, h (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hbad, ENNReal.ofReal (Real.exp (-(n : ℝ) * ε)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hbad : ε < disagreeFrac h fstar := (Finset.mem_filter.mp hh).2
        refine (withoutReplacement_zero_empRisk_le_exp hX hn hf hS h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) n, hε0]
    _ = (Hbad.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal ((H.card : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Setting-level finite-class without-replacement generalization bound connecting directly to
`Assumptions.Setting`, `Population.Uniform`, `Objective.ZeroOne`, `s.empRisk`, and `s.risk`. -/
theorem withoutReplacement_setting_finite_class_bound
    [MeasurableSingletonClass Y] {Θ U : Type*} [Fintype Θ] [MeasurableSpace U] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (s : Setting X Y Y Θ U n)
    (hP : Population.Uniform s.population)
    {fstar : X → Y} (hf : Task.Deterministic s.task fstar)
    [IsFiniteKernel s.task]
    (hS : Sampling.WithoutReplacement s.task s.sampling)
    (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ : Θ, Measurable (s.pointLoss θ))
    {ε : ℝ} (hε : 0 < ε) :
    s.sampling {d | ∃ θ : Θ, s.empRisk d θ = 0 ∧ ε < s.risk θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  have : Nonempty X := Fintype.card_pos_iff.mp hX
  have : IsProbabilityMeasure s.population := hP.probability
  have : IsFiniteMeasure s.population := inferInstance
  let H : Finset (X → Y) := Finset.univ.image s.model
  have hcardH : (H.card : ℝ) ≤ (Fintype.card Θ : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := s.model) (s := Finset.univ)).trans_eq
      (Finset.card_univ)
  have hsub :
      {d : Fin n → X × Y | ∃ θ : Θ, s.empRisk d θ = 0 ∧ ε < s.risk θ} ⊆
        {d : Fin n → X × Y | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} := by
    rintro d ⟨θ, hemp, hrisk⟩
    refine ⟨s.model θ, Finset.mem_image_of_mem _ (Finset.mem_univ θ), ?_, ?_⟩
    · have hsum0 : ∑ i : Fin n, s.pointLoss θ (d i) = 0 := by
        unfold Setting.empRisk StatLean.StatisticalLearning.empRisk at hemp
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, s.pointLoss θ (d i) = 0 := by
          simpa [div_eq_inv_mul] using hemp
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hnR)
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ s.pointLoss θ (d i) := fun i _ =>
        (s.pointLoss_mem_Icc hloss θ (d i)).1
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
      intro i
      have hi := hzero i (Finset.mem_univ i)
      unfold Setting.pointLoss at hi
      rw [hloss] at hi
      by_contra hne
      simp [hne] at hi
    · rw [s.risk_eq_taskDist hf hloss (hmeas θ), hP, taskDist_uniformOn_eq_disagreeFrac,
        ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)] at hrisk
      exact hrisk
  calc s.sampling {d | ∃ θ : Θ, s.empRisk d θ = 0 ∧ ε < s.risk θ}
      ≤ s.sampling {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal ((H.card : ℝ) * Real.exp (-(n : ℝ) * ε)) :=
        withoutReplacement_finite_class_zero_empRisk_bound hn1 hn hf hS H hε
    _ ≤ ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcardH (Real.exp_nonneg _))

end Probability

end OpenTheory.Generative.FiniteWithoutReplacement
