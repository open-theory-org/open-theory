import Foundations.Probability.Hypergeometric
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Finite-Class Uniform Generalization Under Without-Replacement Sampling

Layer 5 (`Theorems.Generalization.WithoutReplacement`) grounds finite-space without-replacement
generalization theory directly onto Layer 1–4 primitives (`Foundations.Probability.Hypergeometric`,
`Objects.BatchSetup`, `Objects.Derived`, `Objects.Metrics`, `Assumptions.World.{Population,Task,
Sampling}`, `Assumptions.Learner.Objective`, and `Problems.{Taxonomy,Guarantees,Dominance}`):

* **Probability-measure & deterministic-map bridges** for `Assumptions.World.Sampling.WithoutReplacement`
  reusing `Foundations.Probability.Hypergeometric` (`isProbabilityMeasure_withoutReplacement_of_le`,
  `isProbabilityMeasure_withoutReplacement`, `withoutReplacement_deterministic_eq_map`);
* **Exact hypergeometric survival and stratified union bounds** (`withoutReplacement_zero_empRisk_eq`,
  `withoutReplacement_zero_empRisk_le_exp`, `withoutReplacement_stratified_union_bound`,
  `withoutReplacement_finite_class_hypergeom_bound`, `withoutReplacement_finite_class_zero_empRisk_bound`);
* **Layer 2 `BatchSetup`-grounded bounds** (`withoutReplacement_setup_hypergeom_bound`,
  `withoutReplacement_setup_finite_class_bound`) under `Population.Uniform`, `Task.Deterministic`,
  `Sampling.WithoutReplacement`, and `Objective.ZeroOne` — with automatic measurability of finite-domain
  `0-1` loss;
* **First-class `TheoremFamily` records and kernel-checked `Dominates` edges**:
  `withoutReplacementHypergeomFamily`, `withoutReplacementExpFamily`,
  `withoutReplacementGuardedExpFamily`, proving `withoutReplacementHypergeom_dominates_exp` and
  `withoutReplacementExp_dominates_guarded`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Foundations.Probability.Hypergeometric
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Learner OpenTheory.Problems
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Generalization.WithoutReplacement

/-! ## Probability-Measure & Deterministic Bridges for `Sampling.WithoutReplacement` -/

section Bridges

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

omit [MeasurableSingletonClass X] in
/-- `Sampling.WithoutReplacement κ S` is definitionally `S = withoutReplacementLaw κ n`. -/
theorem withoutReplacement_iff_eq_law {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {S : BatchSampling X Y n} :
    Sampling.WithoutReplacement κ S ↔ S = withoutReplacementLaw κ n :=
  Iff.rfl

/-- `Sampling.WithoutReplacement` defines a genuine probability measure whenever `n ≤ |X|`
and the task kernel is Markov. -/
theorem isProbabilityMeasure_withoutReplacement_of_le {n : ℕ} (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : BatchSampling X Y n}
    (hS : Sampling.WithoutReplacement κ S) : IsProbabilityMeasure S := by
  rw [hS]
  exact isProbabilityMeasure_withoutReplacementLaw_of_le hn κ

/-- `Sampling.WithoutReplacement` defines a probability measure under `1 ≤ n ≤ Fintype.card X`. -/
theorem isProbabilityMeasure_withoutReplacement {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : BatchSampling X Y n}
    (hS : Sampling.WithoutReplacement κ S) : IsProbabilityMeasure S := by
  rw [hS]
  exact isProbabilityMeasure_withoutReplacementLaw hn1 hn κ

omit [Fintype X] [MeasurableSingletonClass X] in
/-- For a deterministic task `κ` with target `fstar`, `Sampling.labelled κ x` is the Dirac mass
at `i ↦ (x i, fstar (x i))`. -/
theorem labelled_deterministic_eq_dirac {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {fstar : X → Y} (hf : Task.Deterministic κ fstar) (x : Fin n → X) :
    Sampling.labelled κ x = Measure.dirac (fun i => (x i, fstar (x i))) :=
  labelledKernel_deterministic_eq_dirac hf x

/-- Under a deterministic task, without-replacement sampling is the pushforward of uniform
injective `n`-tuples along `x ↦ (i ↦ (x i, fstar (x i)))`. -/
theorem withoutReplacement_deterministic_eq_map {n : ℕ} {κ : Kernel X Y} [IsFiniteKernel κ]
    {fstar : X → Y} (hf : Task.Deterministic κ fstar) {S : BatchSampling X Y n}
    (hS : Sampling.WithoutReplacement κ S) :
    S = (uniformOn {x : Fin n → X | Function.Injective x}).map
      (fun x i => (x i, fstar (x i))) := by
  rw [hS]
  exact withoutReplacementLaw_deterministic_eq_map hf

end Bridges

/-! ## Disagreement Sets & Finite-Class Without-Replacement Bounds -/

section FiniteClass

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y]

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

/-- Automatic measurability of `0-1` agreement on `X × Y` when `X` is finite with measurable
singletons and `Y` has measurable singletons. -/
theorem measurable_zeroOne_pair [MeasurableSingletonClass Y] [DecidableEq Y] (h : X → Y) :
    Measurable (fun z : X × Y => if h z.1 = z.2 then (0 : ℝ) else 1) := by
  have hset : MeasurableSet {z : X × Y | h z.1 = z.2} := by
    have heq : {z : X × Y | h z.1 = z.2} = ⋃ x : X, ({x} : Set X) ×ˢ ({h x} : Set Y) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun x =>
      (measurableSet_singleton x).prod (measurableSet_singleton (h x))
  exact Measurable.ite hset measurable_const measurable_const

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
    (hf : Task.Deterministic κ fstar) {S : BatchSampling X Y n}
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
    {S : BatchSampling X Y n} (hS : Sampling.WithoutReplacement κ S) (h : X → Y) :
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
    (hf : Task.Deterministic κ fstar) {S : BatchSampling X Y n}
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

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] in
/-- The hypergeometric survival factor at ceiling threshold `⌈ε * N⌉₊` is always bounded above by
the exponential rate `Real.exp (-n * ε)` for `1 ≤ n ≤ N` and any `ε : ℝ`. -/
theorem hypergeom_ceil_le_exp {N n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) (ε : ℝ) :
    (((N - Nat.ceil (ε * (N : ℝ))).descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ≤
      Real.exp (-(n : ℝ) * ε) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hle : Nat.ceil (ε * (N : ℝ)) ≤ N
  · refine (descFactorial_div_le_exp hN hle hn).trans (Real.exp_le_exp.mpr ?_)
    have hceil : ε * (N : ℝ) ≤ (Nat.ceil (ε * (N : ℝ)) : ℝ) := Nat.le_ceil _
    have hdiv : ε ≤ (Nat.ceil (ε * (N : ℝ)) : ℝ) / (N : ℝ) := (le_div_iff₀ hNR).mpr hceil
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have hzero : N - Nat.ceil (ε * (N : ℝ)) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
    have hdesc0 : (0 : ℕ).descFactorial n = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero, hdesc0, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- **Sharp hypergeometric finite-class without-replacement uniform generalization bound:**
for any finite class `H : Finset (X → Y)`, deterministic target `fstar`, `ε : ℝ`, and
`1 ≤ n ≤ Fintype.card X`,
`Pr[∃ h ∈ H, (∀ i, h (S i).1 = (S i).2) ∧ ε < disagreeFrac h fstar]`
`≤ |H| * ((|X| - ⌈ε |X|⌉₊).descFactorial n / |X|.descFactorial n)`. -/
theorem withoutReplacement_finite_class_hypergeom_bound [MeasurableSingletonClass Y] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsFiniteKernel κ] {fstar : X → Y} (hf : Task.Deterministic κ fstar)
    {S : BatchSampling X Y n} (hS : Sampling.WithoutReplacement κ S)
    (H : Finset (X → Y)) (ε : ℝ) :
    S {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} ≤
      ENNReal.ofReal
        ((H.card : ℝ) *
          (((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
            ((Fintype.card X).descFactorial n : ℝ))) := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  have hXR : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hX
  let Hbad : Finset (X → Y) := H.filter (fun h => ε < disagreeFrac h fstar)
  let c : ℝ :=
    ((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
      ((Fintype.card X).descFactorial n : ℝ)
  have hsub :
      {d : Fin n → X × Y | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} ⊆
        ⋃ h ∈ Hbad, {d : Fin n → X × Y | ∀ i, h (d i).1 = (d i).2} := by
    rintro d ⟨h, hhH, hfit, hbad⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hbad⟩) hfit
  calc S {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar}
      ≤ S (⋃ h ∈ Hbad, {d | ∀ i, h (d i).1 = (d i).2}) := measure_mono hsub
    _ ≤ ∑ h ∈ Hbad, S {d | ∀ i, h (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hbad, ENNReal.ofReal c := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hbad : ε < disagreeFrac h fstar := (Finset.mem_filter.mp hh).2
        rw [withoutReplacement_zero_empRisk_eq hn hf hS h]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlt_mul : ε * (Fintype.card X : ℝ) < (disagreeCount h fstar : ℝ) := by
          unfold disagreeFrac at hbad
          exact (lt_div_iff₀ hXR).mp hbad
        have hceil_le : Nat.ceil (ε * (Fintype.card X : ℝ)) ≤ disagreeCount h fstar :=
          Nat.ceil_le.mpr hlt_mul.le
        have hsub_le : Fintype.card X - disagreeCount h fstar ≤
            Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ)) :=
          Nat.sub_le_sub_left hceil_le (Fintype.card X)
        have hdesc_le : ((Fintype.card X - disagreeCount h fstar).descFactorial n : ℝ) ≤
            ((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) := by
          exact_mod_cast Nat.descFactorial_le n hsub_le
        have hden_pos : (0 : ℝ) < ((Fintype.card X).descFactorial n : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
        exact div_le_div_of_nonneg_right hdesc_le hden_pos.le
    _ = (Hbad.card : ℝ≥0∞) * ENNReal.ofReal c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal c :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal ((H.card : ℝ) * c) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Exponential finite-class without-replacement uniform generalization bound:**
derived directly as a corollary of `withoutReplacement_finite_class_hypergeom_bound` via
`hypergeom_ceil_le_exp`. -/
theorem withoutReplacement_finite_class_zero_empRisk_bound [MeasurableSingletonClass Y] {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    {κ : Kernel X Y} [IsFiniteKernel κ] {fstar : X → Y} (hf : Task.Deterministic κ fstar)
    {S : BatchSampling X Y n} (hS : Sampling.WithoutReplacement κ S)
    (H : Finset (X → Y)) (ε : ℝ) :
    S {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} ≤
      ENNReal.ofReal ((H.card : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
  refine (withoutReplacement_finite_class_hypergeom_bound hn1 hn hf hS H ε).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (hypergeom_ceil_le_exp hn1 hn ε) (Nat.cast_nonneg _)

/-! ## Layer 2 `BatchSetup`-Grounded Bounds -/

section SetupBounds

variable [MeasurableSingletonClass Y] [DecidableEq Y]
  {Θ U : Type*} [Fintype Θ] [MeasurableSpace U]

omit [Fintype X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype Θ] in
/-- Under `Objective.ZeroOne`, zero real empirical risk on `n ≥ 1` examples is equivalent to
exact interpolation `∀ i, s.model θ (d i).1 = (d i).2`. -/
theorem realEmpRisk_eq_zero_iff_forall_eq {n : ℕ} (hn1 : 1 ≤ n)
    (s : BatchSetup X Y Y Θ U n) (hloss : Objective.ZeroOne s.loss)
    (d : Fin n → X × Y) (θ : Θ) :
    realEmpRisk s d θ = 0 ↔ ∀ i, s.model θ (d i).1 = (d i).2 := by
  have hpoint : ∀ i : Fin n, pointLossReal s θ (d i) =
      if s.model θ (d i).1 = (d i).2 then (0 : ℝ) else 1 := by
    intro i
    unfold Objective.ZeroOne at hloss
    simp [pointLossReal, pointLoss, hloss]
  constructor
  · intro hemp
    have hsum0 : ∑ i : Fin n, pointLossReal s θ (d i) = 0 := by
      unfold realEmpRisk StatLean.StatisticalLearning.empRisk at hemp
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, pointLossReal s θ (d i) = 0 := by
        simpa [div_eq_inv_mul] using hemp
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hnR)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ pointLossReal s θ (d i) := by
      intro i _
      rw [hpoint i]
      split_ifs <;> norm_num
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    intro i
    have hi := hzero i (Finset.mem_univ i)
    rw [hpoint i] at hi
    by_contra hne
    simp [hne] at hi
  · intro hall
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk
    have hsum0 : ∑ i : Fin n, pointLossReal s θ (d i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hpoint i, ite_eq_left (hall i)]
    simp [hsum0]

omit [Fintype Θ] in
/-- Under `Population.Uniform`, `Task.Deterministic`, and `Objective.ZeroOne`, `realRisk s θ`
equals `disagreeFrac (s.model θ) fstar` (with zero extra measurability hypothesis). -/
theorem realRisk_eq_disagreeFrac_of_uniform_det {n : ℕ} (hX : 0 < Fintype.card X)
    (s : BatchSetup X Y Y Θ U n)
    (hP : Population.Uniform s.world.population)
    {fstar : X → Y} (hf : Task.Deterministic s.world.task fstar)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) :
    realRisk s θ = disagreeFrac (s.model θ) fstar := by
  have : Nonempty X := Fintype.card_pos_iff.mp hX
  have : IsProbabilityMeasure s.world.population := hP.probability
  have hpoint : pointLossReal s θ =
      fun z : X × Y => if s.model θ z.1 = z.2 then (0 : ℝ) else 1 := by
    funext z
    unfold Objective.ZeroOne at hloss
    simp [pointLossReal, pointLoss, hloss]
  unfold realRisk StatLean.StatisticalLearning.risk dataLaw
  rw [hpoint,
    Task.Deterministic.zeroOne_realRisk_eq_taskDist s.world hf (measurable_zeroOne_pair _),
    hP, taskDist_uniformOn_eq_disagreeFrac, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]

/-- **Sharp `BatchSetup`-level hypergeometric without-replacement generalization bound**:
grounded directly on `Objects.BatchSetup`, `Population.Uniform`, `Task.Deterministic`,
`Sampling.WithoutReplacement`, `Objective.ZeroOne`, `Derived.realEmpRisk`, and `Derived.realRisk`. -/
theorem withoutReplacement_setup_hypergeom_bound {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (s : BatchSetup X Y Y Θ U n)
    (hP : Population.Uniform s.world.population)
    {fstar : X → Y} (hf : Task.Deterministic s.world.task fstar)
    [IsFiniteKernel s.world.task]
    (hS : Sampling.WithoutReplacement s.world.task s.sampling)
    (hloss : Objective.ZeroOne s.loss)
    (ε : ℝ) :
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal
        ((Fintype.card Θ : ℝ) *
          (((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
            ((Fintype.card X).descFactorial n : ℝ))) := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hn
  let H : Finset (X → Y) := Finset.univ.image s.model
  have hcardH : (H.card : ℝ) ≤ (Fintype.card Θ : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := s.model) (s := Finset.univ)).trans_eq
      Finset.card_univ
  have hsub :
      {d : Fin n → X × Y | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ⊆
        {d : Fin n → X × Y | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} := by
    rintro d ⟨θ, hemp, hrisk⟩
    refine ⟨s.model θ, Finset.mem_image_of_mem _ (Finset.mem_univ θ), ?_, ?_⟩
    · exact (realEmpRisk_eq_zero_iff_forall_eq hn1 s hloss d θ).mp hemp
    · rwa [realRisk_eq_disagreeFrac_of_uniform_det hX s hP hf hloss θ] at hrisk
  have hc0 : 0 ≤
      (((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
        ((Fintype.card X).descFactorial n : ℝ)) := by positivity
  calc s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ}
      ≤ s.sampling {d | ∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < disagreeFrac h fstar} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal
          ((H.card : ℝ) *
            (((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
              ((Fintype.card X).descFactorial n : ℝ))) :=
        withoutReplacement_finite_class_hypergeom_bound hn1 hn hf hS H ε
    _ ≤ ENNReal.ofReal
          ((Fintype.card Θ : ℝ) *
            (((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
              ((Fintype.card X).descFactorial n : ℝ))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcardH hc0)

/-- **Exponential `BatchSetup`-level finite-class without-replacement generalization bound**,
derived from `withoutReplacement_setup_hypergeom_bound`. -/
theorem withoutReplacement_setup_finite_class_bound {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (s : BatchSetup X Y Y Θ U n)
    (hP : Population.Uniform s.world.population)
    {fstar : X → Y} (hf : Task.Deterministic s.world.task fstar)
    [IsFiniteKernel s.world.task]
    (hS : Sampling.WithoutReplacement s.world.task s.sampling)
    (hloss : Objective.ZeroOne s.loss)
    (ε : ℝ) :
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-(n : ℝ) * ε)) := by
  refine (withoutReplacement_setup_hypergeom_bound hn1 hn s hP hf hS hloss ε).trans ?_
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hypergeom_ceil_le_exp hn1 hn ε) (Nat.cast_nonneg _))

end SetupBounds

end FiniteClass

/-! ## Layer 4 `TheoremFamily` & Kernel-Checked `Dominates` Structure -/

section Families

variable (X Y Θ U : Type*) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq Y]
  [Fintype Θ] [MeasurableSpace U]

/-- Canonical assumption region for finite-space uniform deterministic without-replacement
classification under `0-1` loss on `Objects.BatchSetup`. -/
def WithoutReplacementRegion (n : ℕ) : BatchRegion X Y Y Θ U n :=
  {s | Population.Uniform s.world.population ∧
       (∃ fstar : X → Y, Task.Deterministic s.world.task fstar) ∧
       (∃ _ : IsFiniteKernel s.world.task, Sampling.WithoutReplacement s.world.task s.sampling) ∧
       Objective.ZeroOne s.loss}

/-- Guarded assumption region carrying an explicit `Sampling.GuardedWithoutReplacement` witness. -/
def GuardedWithoutReplacementRegion (n : ℕ) : BatchRegion X Y Y Θ U n :=
  {s | Population.Uniform s.world.population ∧
       (∃ fstar : X → Y, Task.Deterministic s.world.task fstar) ∧
       (∃ _ : IsMarkovKernel s.world.task,
         Sampling.GuardedWithoutReplacement s.world.task s.sampling) ∧
       Objective.ZeroOne s.loss}

/-- Sharp hypergeometric without-replacement finite-class generalization `TheoremFamily`. -/
def withoutReplacementHypergeomFamily {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (ε : ℝ) : TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := WithoutReplacementRegion X Y Θ U n
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal
        ((Fintype.card Θ : ℝ) *
          (((Fintype.card X - Nat.ceil (ε * (Fintype.card X : ℝ))).descFactorial n : ℝ) /
            ((Fintype.card X).descFactorial n : ℝ)))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨fstar, hf⟩, ⟨hfin, hS⟩, hloss⟩
    have : IsFiniteKernel s.world.task := hfin
    exact withoutReplacement_setup_hypergeom_bound hn1 hn s hP hf hS hloss ε

/-- Exponential without-replacement finite-class generalization `TheoremFamily`. -/
def withoutReplacementExpFamily {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (ε : ℝ) : TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := WithoutReplacementRegion X Y Θ U n
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-(n : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨fstar, hf⟩, ⟨hfin, hS⟩, hloss⟩
    have : IsFiniteKernel s.world.task := hfin
    exact withoutReplacement_setup_finite_class_bound hn1 hn s hP hf hS hloss ε

/-- Guarded exponential without-replacement `TheoremFamily` (restricted to
`GuardedWithoutReplacementRegion`). -/
def withoutReplacementGuardedExpFamily {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (ε : ℝ) : TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := GuardedWithoutReplacementRegion X Y Θ U n
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-(n : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨fstar, hf⟩, ⟨hmk, hG⟩, hloss⟩
    have : IsMarkovKernel s.world.task := hmk
    exact withoutReplacement_setup_finite_class_bound hn1 hn s hP hf hG.withoutReplacement hloss ε

/-- **Kernel-checked dominance (`hypergeom ⪰ exp`)**: the falling-factorial hypergeometric bound
dominates the exponential finite-class bound on the exact same without-replacement region. -/
theorem withoutReplacementHypergeom_dominates_exp {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (ε : ℝ) :
    Dominates
      (withoutReplacementHypergeomFamily X Y Θ U hn1 hn ε).toClaimSpec
      (withoutReplacementExpFamily X Y Θ U hn1 hn ε).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun _ _ hhyp => ?_⟩
  exact hhyp.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hypergeom_ceil_le_exp hn1 hn ε) (Nat.cast_nonneg _)))

/-- **Kernel-checked dominance (`exp ⪰ guarded-exp`)**: the unguarded region (under `1 ≤ n ≤ |X|`)
dominates the guarded-witness specialization. -/
theorem withoutReplacementExp_dominates_guarded {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Fintype.card X)
    (ε : ℝ) :
    Dominates
      (withoutReplacementExpFamily X Y Θ U hn1 hn ε).toClaimSpec
      (withoutReplacementGuardedExpFamily X Y Θ U hn1 hn ε).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro s ⟨hP, hf, ⟨hmk, hG⟩, hloss⟩
  have : IsMarkovKernel s.world.task := hmk
  exact ⟨hP, hf, ⟨inferInstance, hG.withoutReplacement⟩, hloss⟩

end Families

end OpenTheory.Theorems.Generalization.WithoutReplacement
