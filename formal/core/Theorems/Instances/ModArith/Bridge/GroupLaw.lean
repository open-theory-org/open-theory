import Theorems.Instances.ModArith.Bridge.ModularAddition
import Foundations.Probability.BinomialTail
import Problems.BridgeContract
import Problems.Dominance

/-! # Sampled Identification of the Modular Group Law (`Theorems/Instances/ModArith/Bridge/GroupLaw.lean`)

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLaw`) upgrades legacy
`Bridge/Demo/GroupLaw.lean` onto the Stage 2/3 spine (`Objects.BatchSetup`, `Objects.Derived`,
`Assumptions.Instances.ModArith.addTarget`, `Foundations.Probability.BinomialTail`,
`Problems.BlackBoxTesterCert`, `Problems.CoupledEmpiricalBridgeContract`, `Problems.TheoremFamily`,
and kernel-checked `Problems.Dominates` / `Problems.StrictlyDominates` over `ModularAddition`):

1. **Generator Shift-Vote Test (`generatorCheck`, `generator_accept_le`)**: tests whether
   `vote f x y = 1` has strict majority `> 1/2` from `m` uniform shift queries using
   `Foundations.Probability.count_upper_tail` (zero duplicated Hoeffding proofs).
2. **Three-Test Unconditional Localization (`locate_groupLaw`, `groupLawTesterCert`)**: removes
   the untested generator-vote hypotheses `1/2 < voteRate f (1, 0) 1` and
   `1/2 < voteRate f (0, 1) 1` of `ModularAddition.locate_modularAddition`, paying ONE Hoeffding
   tail `exp (-2 * m * t ^ 2)` on `groupLawQueryLaw p m`, and inhabits `Problems.BlackBoxTesterCert`
   at `AccessModel.queries` for the exact singleton `{addTarget p}`.
3. **Exact Group-Law End-to-End Chain (`modularAddition_chain_exact`,
   `modularAddition_chain_exact_full`, `groupLaw_ermChainCoupledContract`)**: certifies BOTH
   `taskDist P f (addTarget p) ≤ η` (`s ∈ NearDetTask η {GroupLaw}`), `realRisk s (erm S) ≤ η + gap`,
   AND `taskDist P (pairLinear (erm S)) (addTarget p) ≤ 2 * η + gap`, with failure probability at
   most `max (exp (-2 * m * t ^ 2)) δ`.
4. **Kernel-Checked Dominance over `ModularAddition`**:
   - `locate_groupLaw_strictlyDominates_conditioned` (`Problems.StrictlyDominates` for `2 ≤ p`):
     unconditional three-test `locate_groupLaw` strictly drops the untested generator-vote region
     assumptions of `locate_modularAddition` (witnessed by `fun _ => 0`);
   - `groupLaw_chain_exact_full_dominates_additive_threeTest` (`Problems.Dominates`): on the exact
     same `BatchSetup` region, `modularAddition_chain_exact_full` certifies the strictly smaller
     singleton region `{GroupLaw} ⊂ {IsAddHom}` plus the exact `2 * η + gap` distance bound to
     `addTarget p`, strictly entailing the additive-map chain conclusion.
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.BinomialTail OpenTheory.Foundations.Probability
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.Testers
open OpenTheory.Theorems.Bridge.EndToEndChain
open OpenTheory.Theorems.Instances.ModArith.Bridge.ModularAddition
open scoped ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLaw

private theorem zmodConst_nonneg : 0 ≤ (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

variable {p : ℕ} [NeZero p]

/-! ## 1. Generator Shift-Vote Test & Unconditional Three-Test Localization -/

/-- A shift `y` votes for the prescribed label `1` of generator `x`. -/
def generatorCheck (x : ZMod p × ZMod p) (f : ZMod p × ZMod p → ZMod p)
    (y : ZMod p × ZMod p) : Prop :=
  LinearityZMod.vote f x y = 1

omit [NeZero p] in
/-- Every shift vote for `addTarget p` at generator `(1, 0)` equals `1`. -/
theorem generatorCheck_fst_addTarget (y : ZMod p × ZMod p) :
    generatorCheck (1, 0) (addTarget p) y := by
  simp [generatorCheck, LinearityZMod.vote, addTarget]

omit [NeZero p] in
/-- Every shift vote for `addTarget p` at generator `(0, 1)` equals `1`. -/
theorem generatorCheck_snd_addTarget (y : ZMod p × ZMod p) :
    generatorCheck (0, 1) (addTarget p) y := by
  simp [generatorCheck, LinearityZMod.vote, addTarget]

/-- An acceptance at violation threshold `1 / 2 - t` is rare when the shift-vote lacks a strict
majority (`voteRate f x 1 ≤ 1 / 2`). -/
theorem generator_accept_le (f : ZMod p × ZMod p → ZMod p) (x : ZMod p × ZMod p)
    {t : ℝ} (ht : 0 ≤ t) (hx : LinearityZMod.voteRate f x 1 ≤ 1 / 2) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) m
        {qs | Accepts (generatorCheck x) f (1 / 2 - t) qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  classical
  let E : Set (ZMod p × ZMod p) := {y | generatorCheck x f y}
  let D : Measure (ZMod p × ZMod p) := uniformOn (Set.univ : Set (ZMod p × ZMod p))
  have hE : MeasurableSet E := (Set.toFinite _).measurableSet
  have hrate : D.real E = LinearityZMod.voteRate f x 1 := by
    rw [Measure.real, show D E = ENNReal.ofReal (LinearityZMod.voteRate f x 1) from
      uniformOn_univ_setOf (generatorCheck x f), ENNReal.toReal_ofReal]
    unfold LinearityZMod.voteRate
    positivity
  refine (measure_mono ?_).trans (count_upper_tail (D := D) hE ht m)
  intro qs hqs
  change (violations (generatorCheck x) f qs : ℝ) ≤ (1 / 2 - t) * m at hqs
  change (m : ℝ) * (D.real E + t) ≤ BinomialTail.count E qs
  have hc := count_add_count_compl E qs
  have hc' : (BinomialTail.count E qs : ℝ) + violations (generatorCheck x) f qs = m := by
    exact_mod_cast hc
  rw [hrate]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Independent batches of `m` queries for BLR additivity and the two generator shift votes. -/
def groupLawQueryLaw (p : ℕ) [NeZero p] (m : ℕ) :
    Measure ((Fin m → (ZMod p × ZMod p) × (ZMod p × ZMod p)) ×
      (Fin m → ZMod p × ZMod p) × (Fin m → ZMod p × ZMod p)) :=
  (sampleLaw (uniformOn Set.univ) m).prod
    ((sampleLaw (uniformOn Set.univ) m).prod (sampleLaw (uniformOn Set.univ) m))

instance instIsProbabilityMeasureGroupLawQueryLaw (p : ℕ) [NeZero p] (m : ℕ) :
    IsProbabilityMeasure (groupLawQueryLaw p m) := by
  unfold groupLawQueryLaw
  infer_instance

/-- **Unconditional three-test localization for `addTarget p` (`Task.GroupLaw`)**:
for any fixed target `f : (ZMod p)² → ZMod p`, the far-and-accept event costs ONE Hoeffding tail
`exp (-2 * m * t ^ 2)`. If either generator vote lacks a strict majority, its own shift-vote test
controls the event; otherwise BLR additivity controls it via `locate_modularAddition`. -/
theorem locate_groupLaw (f : ZMod p × ZMod p → ZMod p)
    {τ t : ℝ} (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (m : ℕ) :
    groupLawQueryLaw p m
      {qs | Accepts linearityCheck f τ qs.1 ∧
        Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
        Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2 ∧
        ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
          taskDist (uniformOn Set.univ) f (addTarget p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have hset : {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g} = {addTarget p} := by
    ext g
    rfl
  have hdist : distToSet (uniformOn Set.univ) f {g | Task.GroupLaw g} =
      taskDist (uniformOn Set.univ) f (addTarget p) := by
    rw [hset]
    simp [distToSet]
  unfold groupLawQueryLaw
  by_cases h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1
  · by_cases h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1
    · have h := locate_modularAddition f h₁ h₂ ht hτt m
      rw [hdist] at h
      refine (measure_mono (t := {qs | Accepts linearityCheck f τ qs ∧
        ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
          taskDist (uniformOn Set.univ) f (addTarget p)} ×ˢ Set.univ)
        (fun qs hqs => ⟨⟨hqs.1, hqs.2.2.2⟩, trivial⟩)).trans ?_
      rwa [Measure.prod_prod, measure_univ, mul_one]
    · refine (measure_mono (t := Set.univ ×ˢ (Set.univ ×ˢ
        {qs | Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs}))
        (fun qs hqs => ⟨trivial, trivial, hqs.2.2.1⟩)).trans ?_
      rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
      exact generator_accept_le f (0, 1) ht (le_of_not_gt h₂) m
  · refine (measure_mono (t := Set.univ ×ˢ
      ({qs | Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs} ×ˢ Set.univ))
      (fun qs hqs => ⟨trivial, hqs.2.1, trivial⟩)).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    exact generator_accept_le f (1, 0) ht (le_of_not_gt h₁) m

/-! ## 2. `Problems.BlackBoxTesterCert` for the Exact Group Law (`AccessModel.queries`) -/

section GroupLawCert

open scoped Classical

/-- Observed three-test black-box transcript: `m₀` BLR additivity query-outcomes paired with
`m₀` shift-vote query-outcomes for each generator `(1, 0)` and `(0, 1)`. -/
abbrev GroupLawTranscript (p m₀ : ℕ) :=
  (Fin m₀ → ((ZMod p × ZMod p) × (ZMod p × ZMod p)) × Bool) ×
  (Fin m₀ → (ZMod p × ZMod p) × Bool) ×
  (Fin m₀ → (ZMod p × ZMod p) × Bool)

/-- Black-box observation map evaluating `linearityCheck` and both generator shift-vote checks
on the three independent query batches. -/
def groupLawOutcomeMap (f : ZMod p × ZMod p → ZMod p) (m₀ : ℕ) :
    ((Fin m₀ → (ZMod p × ZMod p) × (ZMod p × ZMod p)) ×
      (Fin m₀ → ZMod p × ZMod p) × (Fin m₀ → ZMod p × ZMod p)) →
    GroupLawTranscript p m₀ :=
  fun qs =>
    (queryOutcomeMap linearityCheck f qs.1,
     queryOutcomeMap (generatorCheck (1, 0)) f qs.2.1,
     queryOutcomeMap (generatorCheck (0, 1)) f qs.2.2)

/-- Transcript-only acceptance predicate for the three-test group-law tester: accepts when BLR
rejects at most a `τ₀` fraction AND each generator check rejects at most a `1/3` fraction
(valid for all effective margins `t' = min t (1 / 6 - τ₀) ≤ 1 / 6`, since `1 / 3 ≤ 1 / 2 - t'`). -/
def acceptsGroupLawTranscript {p m₀ : ℕ} (τ₀ : ℝ) (ω : GroupLawTranscript p m₀) : Prop :=
  acceptsTranscript τ₀ ω.1 ∧
  acceptsTranscript (1 / 3) ω.2.1 ∧
  acceptsTranscript (1 / 3) ω.2.2

/-- **`Problems.BlackBoxTesterCert` at `AccessModel.queries` for the exact modular group law**
`{g | Task.GroupLaw g} = {addTarget p}` with threshold `0 ≤ τ₀ ≤ 1 / 6` and query budget `m₀`
per sub-test. -/
def groupLawTesterCert (p : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ)
    (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ 1 / 6) :
    BlackBoxTesterCert (ZMod p × ZMod p → ZMod p) (GroupLawTranscript p m₀)
      {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        {g | Task.GroupLaw g} ≤ ε}) where
  access := .queries
  obsLaw := fun f _ => (groupLawQueryLaw p m₀).map (groupLawOutcomeMap f m₀)
  accepts := fun _ ω => acceptsGroupLawTranscript τ₀ ω
  radius := fun _ t =>
    ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ₀ + min t (1 / 6 - τ₀))
  failProb := fun _ t => ENNReal.ofReal (Real.exp (-2 * m₀ * (min t (1 / 6 - τ₀)) ^ 2))
  sound := fun f _ _ t ht hnot => by
    have hset : {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g} = {addTarget p} := by
      ext g; rfl
    have hdist : distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        {g | Task.GroupLaw g} = taskDist (uniformOn Set.univ) f (addTarget p) := by
      rw [hset]; simp [distToSet]
    have hfar : ENNReal.ofReal ((3 - Real.sqrt 5) / 2) *
        ENNReal.ofReal (τ₀ + min t (1 / 6 - τ₀)) <
          taskDist (uniformOn Set.univ) f (addTarget p) := by
      rw [← hdist]
      exact lt_of_not_ge hnot
    have ht' : 0 ≤ min t (1 / 6 - τ₀) := le_min ht (by linarith)
    have hle16 : τ₀ + min t (1 / 6 - τ₀) ≤ 1 / 6 := by
      have : min t (1 / 6 - τ₀) ≤ 1 / 6 - τ₀ := min_le_right _ _
      linarith
    have h13 : (1 / 3 : ℝ) ≤ 1 / 2 - min t (1 / 6 - τ₀) := by
      have : min t (1 / 6 - τ₀) ≤ 1 / 6 - τ₀ := min_le_right _ _
      linarith
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hsub : groupLawOutcomeMap f m₀ ⁻¹' {ω | acceptsGroupLawTranscript τ₀ ω} ⊆
        {qs | Accepts linearityCheck f τ₀ qs.1 ∧
          Accepts (generatorCheck (1, 0)) f (1 / 2 - min t (1 / 6 - τ₀)) qs.2.1 ∧
          Accepts (generatorCheck (0, 1)) f (1 / 2 - min t (1 / 6 - τ₀)) qs.2.2 ∧
          ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ₀ + min t (1 / 6 - τ₀)) <
            taskDist (uniformOn Set.univ) f (addTarget p)} := by
      intro qs hqs
      rcases hqs with ⟨h1, h2, h3⟩
      have ha1 : Accepts linearityCheck f τ₀ qs.1 := by
        simpa only [acceptsTranscript, Accepts, violations, BinomialTail.count, BinomialTail.hits,
          groupLawOutcomeMap, queryOutcomeMap, decide_eq_false_iff_not, Set.mem_ofPred_eq] using h1
      have ha2 : Accepts (generatorCheck (1, 0)) f (1 / 3) qs.2.1 := by
        simpa only [acceptsTranscript, Accepts, violations, BinomialTail.count, BinomialTail.hits,
          groupLawOutcomeMap, queryOutcomeMap, decide_eq_false_iff_not, Set.mem_ofPred_eq] using h2
      have ha3 : Accepts (generatorCheck (0, 1)) f (1 / 3) qs.2.2 := by
        simpa only [acceptsTranscript, Accepts, violations, BinomialTail.count, BinomialTail.hits,
          groupLawOutcomeMap, queryOutcomeMap, decide_eq_false_iff_not, Set.mem_ofPred_eq] using h3
      refine ⟨ha1, ?_, ?_, hfar⟩
      · exact ha2.trans (mul_le_mul_of_nonneg_right h13 (Nat.cast_nonneg m₀))
      · exact ha3.trans (mul_le_mul_of_nonneg_right h13 (Nat.cast_nonneg m₀))
    exact (measure_mono hsub).trans (locate_groupLaw f ht' hle16 m₀)
  complete := fun f _ _ _ _ hf => by
    have hfeq : f = addTarget p := hf
    subst hfeq
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hemp : groupLawOutcomeMap (addTarget p) m₀ ⁻¹'
        {ω | ¬ acceptsGroupLawTranscript τ₀ ω} = ∅ := by
      ext qs
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨?_, ?_, ?_⟩
      · have hall : ∀ q : (ZMod p × ZMod p) × (ZMod p × ZMod p),
            linearityCheck (addTarget p) q :=
          linearityCheck_of_isAddHom (addTarget_isAddHom p)
        have hacc := accepts_of_forall hτ₀ hall qs.1
        simpa only [acceptsTranscript, Accepts, violations, BinomialTail.count, BinomialTail.hits,
          groupLawOutcomeMap, queryOutcomeMap, decide_eq_false_iff_not, Set.mem_ofPred_eq] using hacc
      · have hacc := accepts_of_forall (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (generatorCheck_fst_addTarget (p := p)) qs.2.1
        simpa only [acceptsTranscript, Accepts, violations, BinomialTail.count, BinomialTail.hits,
          groupLawOutcomeMap, queryOutcomeMap, decide_eq_false_iff_not, Set.mem_ofPred_eq] using hacc
      · have hacc := accepts_of_forall (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (generatorCheck_snd_addTarget (p := p)) qs.2.2
        simpa only [acceptsTranscript, Accepts, violations, BinomialTail.count, BinomialTail.hits,
          groupLawOutcomeMap, queryOutcomeMap, decide_eq_false_iff_not, Set.mem_ofPred_eq] using hacc
    rw [hemp, measure_empty]
    exact zero_le

/-- Exact modular addition `{g | Task.GroupLaw g}` is `Problems.IsBlackBoxTestable` at
`AccessModel.queries`. -/
theorem groupLaw_isBlackBoxTestable (p : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ)
    (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ 1 / 6) :
    IsBlackBoxTestable .queries {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        {g | Task.GroupLaw g} ≤ ε}) :=
  ⟨GroupLawTranscript p m₀, inferInstance, groupLawTesterCert p m₀ τ₀ hτ₀ hτθ, le_rfl⟩

end GroupLawCert

/-! ## 3. Exact Group-Law End-to-End Chains & Coupled Bridge Contract -/

section ExactChain

/-- **Full three-test exact modular-addition chain**: on `(groupLawQueryLaw p m).prod s.sampling`,
either one of the three tests rejects, OR simultaneously:
1. `taskDist s.world.population f (addTarget p) ≤ ENNReal.ofReal η`
   (`s ∈ NearDetTask (ENNReal.ofReal η) {GroupLaw}`),
2. `realRisk s (erm q.2) ≤ η + gap`, AND
3. `taskDist s.world.population (pairLinear (erm q.2)) (addTarget p) ≤ ENNReal.ofReal (2 * η + gap)`,
with failure probability at most `max (exp (-2 * m * t ^ 2)) δ`. -/
theorem modularAddition_chain_exact_full {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.world.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.world.task f) (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    ((groupLawQueryLaw p m).prod s.sampling)
      {pair | Accepts linearityCheck f τ pair.1.1 ∧
        Accepts (generatorCheck (1, 0)) f (1 / 2 - t) pair.1.2.1 ∧
        Accepts (generatorCheck (0, 1)) f (1 / 2 - t) pair.1.2.2 ∧
        ¬ (taskDist s.world.population f (addTarget p) ≤
              ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) ∧
          realRisk s (erm pair.2) ≤
              (3 - Real.sqrt 5) / 2 * (τ + t) +
                2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)) ∧
          taskDist s.world.population (pairLinear (erm pair.2)) (addTarget p) ≤
              ENNReal.ofReal (2 * ((3 - Real.sqrt 5) / 2 * (τ + t)) +
                2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  set η : ℝ := (3 - Real.sqrt 5) / 2 * (τ + t)
  set gap : ℝ := 2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))
  have hκ : 0 ≤ (3 - Real.sqrt 5) / 2 := zmodConst_nonneg
  have hη : 0 ≤ η := mul_nonneg hκ (add_nonneg hτ ht)
  have hgap : 0 ≤ gap := by dsimp [gap]; positivity
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hlog : Real.log (2 * ((Fintype.card (ZMod p × ZMod p) : ℕ) : ℝ) / δ) =
      2 * Real.log p + Real.log (2 / δ) := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul,
      show (2 : ℝ) * (p * p) / δ = (p * p) * (2 / δ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hp.ne']
    ring
  have : IsProbabilityMeasure s.world.population := hP.probability
  have := isProbabilityMeasure_dataLaw s hf
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  by_cases hclose : taskDist s.world.population f (addTarget p) ≤ ENNReal.ofReal η
  · have hnear : s ∈ NearDetTask (ENNReal.ofReal η) ({addTarget p} : Set (_ → _)) :=
      ⟨f, hf, (distToSet_le (by simp)).trans hclose⟩
    have hlearn := erm_realRisk_le_of_nearDetTask_delta s hS hloss
      (fun _ => measurable_of_countable _) (Set.finite_singleton (addTarget p))
      (by
        intro g hg
        rw [Set.mem_singleton_iff] at hg
        exact ⟨(1, 1), by rw [hmodel, pairLinear_one_one, hg]⟩)
      hη hnear erm herm hn hδ hδ1
    rw [hlog] at hlearn
    refine (measure_mono (t := Set.univ ×ˢ {S | η + gap < realRisk s (erm S)})
      (fun pair hpair => ⟨trivial, ?_⟩)).trans ?_
    · change η + gap < realRisk s (erm pair.2)
      apply lt_of_not_ge
      intro hrisk
      refine hpair.2.2.2 ⟨hclose, hrisk, ?_⟩
      have hd : taskDist s.world.population (pairLinear (erm pair.2)) f ≤
          ENNReal.ofReal (η + gap) := by
        rw [realRisk_eq_taskDist s hf hloss (measurable_of_countable _), hmodel] at hrisk
        exact (ENNReal.le_ofReal_iff_toReal_le
          ((taskDist_le_one _ _).trans_lt ENNReal.one_lt_top).ne
          (add_nonneg hη hgap)).mpr hrisk
      refine (taskDist_triangle _ _ _ _).trans ((add_le_add hd hclose).trans ?_)
      rw [← ENNReal.ofReal_add (add_nonneg hη hgap) hη]
      rw [show η + gap + η = 2 * η + gap by ring]
    · rw [Measure.prod_prod, measure_univ, one_mul]
      exact hlearn.trans (le_max_right _ _)
  · have hloc := locate_groupLaw f ht hτt m
    rw [← ENNReal.ofReal_mul hκ, ← hP] at hloc
    refine (measure_mono (t := {qs | Accepts linearityCheck f τ qs.1 ∧
      Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
      Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2 ∧
      ENNReal.ofReal η < taskDist s.world.population f (addTarget p)} ×ˢ Set.univ)
      (fun pair hpair => ⟨⟨hpair.1, hpair.2.1, hpair.2.2.1, lt_of_not_ge hclose⟩, trivial⟩)).trans
      ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact hloc.trans (le_max_left _ _)

/-- **Exact group-law chain** (exact counterpart of legacy `Bridge.Demo.modularAddition_chain_exact`,
derived immediately from `modularAddition_chain_exact_full`). -/
theorem modularAddition_chain_exact {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.world.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.world.task f) (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    ((groupLawQueryLaw p m).prod s.sampling)
      {pair | Accepts linearityCheck f τ pair.1.1 ∧
        Accepts (generatorCheck (1, 0)) f (1 / 2 - t) pair.1.2.1 ∧
        Accepts (generatorCheck (0, 1)) f (1 / 2 - t) pair.1.2.2 ∧
        ¬ (taskDist s.world.population f (pairLinear (1, 1)) ≤
              ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) ∧
          taskDist s.world.population (pairLinear (erm pair.2)) (pairLinear (1, 1)) ≤
              ENNReal.ofReal (2 * ((3 - Real.sqrt 5) / 2 * (τ + t)) +
                2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  refine (measure_mono ?_).trans
    (modularAddition_chain_exact_full s hP hf hS hmodel hloss erm herm hn hτ ht hτt hδ hδ1 m)
  intro pair hpair
  refine ⟨hpair.1, hpair.2.1, hpair.2.2.1, fun hgood => ?_⟩
  rw [pairLinear_one_one] at hpair
  exact hpair.2.2.2 ⟨hgood.1, hgood.2.2⟩

/-- `Problems.CoupledEmpiricalBridgeContract` packaging the three-test exact group-law chain on
`(groupLawQueryLaw p m).prod s.sampling`. -/
def groupLaw_ermChainCoupledContract {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.world.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.world.task f) (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    CoupledEmpiricalBridgeContract
      ((Fin m → (ZMod p × ZMod p) × (ZMod p × ZMod p)) ×
        (Fin m → ZMod p × ZMod p) × (Fin m → ZMod p × ZMod p))
      (Fin n → (ZMod p × ZMod p) × ZMod p) where
  μ₁ := groupLawQueryLaw p m
  μ₂ := s.sampling
  prob₁ := inferInstance
  prob₂ := by
    have : IsProbabilityMeasure s.world.population := hP.probability
    have := isProbabilityMeasure_dataLaw s hf
    rw [hS]
    infer_instance
  accept₁ := {qs | Accepts linearityCheck f τ qs.1 ∧
    Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
    Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2}
  accept₂ := Set.univ
  bad₁ := {qs | Accepts linearityCheck f τ qs.1 ∧
    Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
    Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2 ∧
    ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) <
      taskDist s.world.population f (addTarget p)}
  bad₂ := {S | taskDist s.world.population f (addTarget p) ≤
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) ∧
    (3 - Real.sqrt 5) / 2 * (τ + t) +
      2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)) < realRisk s (erm S)}
  jointBad := {pair | ¬ (taskDist s.world.population f (addTarget p) ≤
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) ∧
    realRisk s (erm pair.2) ≤
      (3 - Real.sqrt 5) / 2 * (τ + t) +
        2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)) ∧
    taskDist s.world.population (pairLinear (erm pair.2)) (addTarget p) ≤
      ENNReal.ofReal (2 * ((3 - Real.sqrt 5) / 2 * (τ + t)) +
        2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))))}
  δ₁ := ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  δ₂ := ENNReal.ofReal δ
  residual := True
  residual_labels :=
    [ "independent-three-test-queries-and-train-sample",
      "iid-training-sample",
      "zero-one-loss",
      "pairLinear-architecture",
      "pre-committed-threshold-tau" ]
  bound₁ := fun _ => by
    have hloc := locate_groupLaw f ht hτt m
    rw [← ENNReal.ofReal_mul zmodConst_nonneg, ← hP] at hloc
    exact hloc
  bound₂ := fun _ => by
    set η : ℝ := (3 - Real.sqrt 5) / 2 * (τ + t)
    set gap : ℝ := 2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))
    have hη : 0 ≤ η := mul_nonneg zmodConst_nonneg (add_nonneg hτ ht)
    have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    have hlog : Real.log (2 * ((Fintype.card (ZMod p × ZMod p) : ℕ) : ℝ) / δ) =
        2 * Real.log p + Real.log (2 / δ) := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul,
        show (2 : ℝ) * (p * p) / δ = (p * p) * (2 / δ) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hp.ne']
      ring
    by_cases hclose : taskDist s.world.population f (addTarget p) ≤ ENNReal.ofReal η
    · have : IsProbabilityMeasure s.world.population := hP.probability
      have hnear : s ∈ NearDetTask (ENNReal.ofReal η) ({addTarget p} : Set (_ → _)) :=
        ⟨f, hf, (distToSet_le (by simp)).trans hclose⟩
      have hlearn := erm_realRisk_le_of_nearDetTask_delta s hS hloss
        (fun _ => measurable_of_countable _) (Set.finite_singleton (addTarget p))
        (by
          intro g hg
          rw [Set.mem_singleton_iff] at hg
          exact ⟨(1, 1), by rw [hmodel, pairLinear_one_one, hg]⟩)
        hη hnear erm herm hn hδ hδ1
      rw [hlog] at hlearn
      exact (measure_mono fun _ h => h.2).trans hlearn
    · have hemp : {S | taskDist s.world.population f (addTarget p) ≤ ENNReal.ofReal η ∧
            η + gap < realRisk s (erm S)} = ∅ := by
        ext S; simp [hclose]
      rw [hemp, measure_empty]
      exact zero_le
  joint_subset := fun _ => by
    rintro ⟨qs, S⟩ ⟨⟨⟨h1, h2, h3⟩, -⟩, hfail⟩
    set η : ℝ := (3 - Real.sqrt 5) / 2 * (τ + t)
    set gap : ℝ := 2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))
    have hη : 0 ≤ η := mul_nonneg zmodConst_nonneg (add_nonneg hτ ht)
    have hgap : 0 ≤ gap := by dsimp [gap]; positivity
    have : IsProbabilityMeasure s.world.population := hP.probability
    by_cases hclose : taskDist s.world.population f (addTarget p) ≤ ENNReal.ofReal η
    · right
      refine ⟨trivial, hclose, ?_⟩
      apply lt_of_not_ge
      intro hrisk
      refine hfail ⟨hclose, hrisk, ?_⟩
      have hd : taskDist s.world.population (pairLinear (erm S)) f ≤
          ENNReal.ofReal (η + gap) := by
        rw [realRisk_eq_taskDist s hf hloss (measurable_of_countable _), hmodel] at hrisk
        exact (ENNReal.le_ofReal_iff_toReal_le
          ((taskDist_le_one _ _).trans_lt ENNReal.one_lt_top).ne
          (add_nonneg hη hgap)).mpr hrisk
      refine (taskDist_triangle _ _ _ _).trans ((add_le_add hd hclose).trans ?_)
      rw [← ENNReal.ofReal_add (add_nonneg hη hgap) hη]
      rw [show η + gap + η = 2 * η + gap by ring]
    · left
      exact ⟨⟨h1, h2, h3, lt_of_not_ge hclose⟩, trivial⟩

end ExactChain

/-! ## 4. `TheoremFamily` Exports & Kernel-Checked Dominance over `ModularAddition` -/

section Dominance

/-- `TheoremFamily` for unconditional three-test localization `locate_groupLaw`
(region = `Set.univ`, zero untested generator-vote assumptions). -/
def locate_groupLaw_theoremFamily (p : ℕ) [NeZero p]
    (τ t : ℝ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (m : ℕ) :
    TheoremFamily (ZMod p × ZMod p → ZMod p) where
  region := Set.univ
  conclusion := fun f =>
    groupLawQueryLaw p m
      {qs | Accepts linearityCheck f τ qs.1 ∧
        Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
        Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2 ∧
        ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
          distToSet (uniformOn Set.univ) f {g | Task.GroupLaw g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  family := .bridge
  signature := blackBoxLocateSignature
  proved := fun f _ => by
    have hset : {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g} = {addTarget p} := by
      ext g; rfl
    have hdist : distToSet (uniformOn Set.univ) f {g | Task.GroupLaw g} =
        taskDist (uniformOn Set.univ) f (addTarget p) := by
      rw [hset]; simp [distToSet]
    dsimp only
    rw [hdist]
    exact locate_groupLaw f ht hτt m

/-- Conditioned three-test localization family (retaining the generator-vote assumptions of
`ModularAddition.locate_modularAddition`). -/
def locate_modularAddition_threeTest_theoremFamily (p : ℕ) [NeZero p]
    (τ t : ℝ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (m : ℕ) :
    TheoremFamily (ZMod p × ZMod p → ZMod p) where
  region := (locate_modularAddition_theoremFamily p τ t ht hτt m).region
  conclusion := (locate_groupLaw_theoremFamily p τ t ht hτt m).conclusion
  family := .bridge
  signature := blackBoxLocateSignature
  proved := fun f _ => (locate_groupLaw_theoremFamily p τ t ht hτt m).proved f trivial

/-- **Kernel-checked `Problems.StrictlyDominates` (`2 ≤ p`)**: unconditional three-test
`locate_groupLaw` strictly dominates the generator-vote-conditioned localization family by
dropping both untested generator-vote assumptions (`1/2 < voteRate f (1, 0) 1` and
`1/2 < voteRate f (0, 1) 1`), separated explicitly by the zero target `fun _ => 0`. -/
theorem locate_groupLaw_strictlyDominates_conditioned (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (τ t : ℝ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (m : ℕ) :
    StrictlyDominates
      (locate_groupLaw_theoremFamily p τ t ht hτt m).toClaimSpec
      (locate_modularAddition_threeTest_theoremFamily p τ t ht hτt m).toClaimSpec := by
  refine ⟨⟨Set.subset_univ _, fun _ _ h => h⟩, ?_⟩
  intro hrev
  have hmem := hrev.1 (Set.mem_univ (fun _ : ZMod p × ZMod p => (0 : ZMod p)))
  have hvote0 : LinearityZMod.voteRate (fun _ : ZMod p × ZMod p => (0 : ZMod p)) (1, 0) 1 = 0 := by
    classical
    have h10 : (0 : ZMod p) ≠ 1 := by
      intro h01
      have hval := congrArg ZMod.val h01
      have hv1 : ((1 : ℕ) : ZMod p).val = 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [ZMod.val_zero] at hval
      simp only [Nat.cast_one] at hv1
      omega
    have hEmpty : {y : ZMod p × ZMod p | generatorCheck (1, 0) (fun _ => (0 : ZMod p)) y} = ∅ := by
      ext y
      simp [generatorCheck, LinearityZMod.vote, h10]
    have hU : uniformOn (Set.univ : Set (ZMod p × ZMod p))
        {y | generatorCheck (1, 0) (fun _ => (0 : ZMod p)) y} =
        ENNReal.ofReal (LinearityZMod.voteRate (fun _ : ZMod p × ZMod p => (0 : ZMod p)) (1, 0) 1) :=
      uniformOn_univ_setOf (generatorCheck (1, 0) (fun _ : ZMod p × ZMod p => (0 : ZMod p)))
    rw [hEmpty, measure_empty] at hU
    have hnonneg : 0 ≤ LinearityZMod.voteRate (fun _ : ZMod p × ZMod p => (0 : ZMod p)) (1, 0) 1 := by
      unfold LinearityZMod.voteRate; positivity
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hU.symm) hnonneg
  have hgt : (1 / 2 : ℝ) < 0 := hvote0 ▸ hmem.1
  linarith

/-- `TheoremFamily` packaging `modularAddition_chain_exact_full` on `BatchSetup`. -/
def modularAddition_chain_exact_full_theoremFamily (p : ℕ) [NeZero p]
    (U : Type*) [MeasurableSpace U] {n : ℕ}
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n) where
  region := modularAdditionChainRegion p U n erm
  conclusion := fun s =>
    ∀ f : ZMod p × ZMod p → ZMod p, Task.Deterministic s.world.task f →
      ((groupLawQueryLaw p m).prod s.sampling)
        {pair | Accepts linearityCheck f τ pair.1.1 ∧
          Accepts (generatorCheck (1, 0)) f (1 / 2 - t) pair.1.2.1 ∧
          Accepts (generatorCheck (0, 1)) f (1 / 2 - t) pair.1.2.2 ∧
          ¬ (taskDist s.world.population f (addTarget p) ≤
                ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) ∧
            realRisk s (erm pair.2) ≤
                (3 - Real.sqrt 5) / 2 * (τ + t) +
                  2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)) ∧
            taskDist s.world.population (pairLinear (erm pair.2)) (addTarget p) ≤
                ENNReal.ofReal (2 * ((3 - Real.sqrt 5) / 2 * (τ + t)) +
                  2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))))} ≤
        max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ)
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs f hf => by
    rcases hs with ⟨hP, -, hS, hmodel, hloss, herm⟩
    exact modularAddition_chain_exact_full s hP hf hS hmodel hloss erm herm hn hτ ht hτt hδ hδ1 m

/-- `TheoremFamily` packaging `modularAddition_chain_exact` on `BatchSetup`. -/
def modularAddition_chain_exact_theoremFamily (p : ℕ) [NeZero p]
    (U : Type*) [MeasurableSpace U] {n : ℕ}
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n) where
  region := modularAdditionChainRegion p U n erm
  conclusion := fun s =>
    ∀ f : ZMod p × ZMod p → ZMod p, Task.Deterministic s.world.task f →
      ((groupLawQueryLaw p m).prod s.sampling)
        {pair | Accepts linearityCheck f τ pair.1.1 ∧
          Accepts (generatorCheck (1, 0)) f (1 / 2 - t) pair.1.2.1 ∧
          Accepts (generatorCheck (0, 1)) f (1 / 2 - t) pair.1.2.2 ∧
          ¬ (taskDist s.world.population f (pairLinear (1, 1)) ≤
                ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)) ∧
            taskDist s.world.population (pairLinear (erm pair.2)) (pairLinear (1, 1)) ≤
                ENNReal.ofReal (2 * ((3 - Real.sqrt 5) / 2 * (τ + t)) +
                  2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n))))} ≤
        max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ)
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs f hf => by
    rcases hs with ⟨hP, -, hS, hmodel, hloss, herm⟩
    exact modularAddition_chain_exact s hP hf hS hmodel hloss erm herm hn hτ ht hτt hδ hδ1 m

/-- Three-test additive-map ERM chain family (same acceptance event as `GroupLaw`, weaker
`NearDetTask {IsAddHom}` + `realRisk` conclusion of `ModularAddition`). -/
def modularAddition_threeTest_additive_theoremFamily (p : ℕ) [NeZero p]
    (U : Type*) [MeasurableSpace U] {n : ℕ}
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n) where
  region := modularAdditionChainRegion p U n erm
  conclusion := fun s =>
    ∀ f : ZMod p × ZMod p → ZMod p, Task.Deterministic s.world.task f →
      ((groupLawQueryLaw p m).prod s.sampling)
        {pair | Accepts linearityCheck f τ pair.1.1 ∧
          Accepts (generatorCheck (1, 0)) f (1 / 2 - t) pair.1.2.1 ∧
          Accepts (generatorCheck (0, 1)) f (1 / 2 - t) pair.1.2.2 ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)))
                {g | Task.IsAddHom g} ∧
            realRisk s (erm pair.2) ≤
                (3 - Real.sqrt 5) / 2 * (τ + t) +
                  2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)))} ≤
        max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ)
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs f hf => by
    have hfull := (modularAddition_chain_exact_full_theoremFamily p U erm hn τ t δ hτ ht hτt
      hδ hδ1 m).proved s hs f hf
    refine (measure_mono ?_).trans hfull
    intro pair hpair
    refine ⟨hpair.1, hpair.2.1, hpair.2.2.1, fun hgood => hpair.2.2.2 ⟨?_, hgood.2.1⟩⟩
    exact ⟨f, hf, (distToSet_le (g := addTarget p) (addTarget_isAddHom p)).trans hgood.1⟩

/-- **Kernel-checked `Problems.Dominates`**: `modularAddition_chain_exact_full` dominates
`modularAddition_chain_exact` on the exact same `BatchSetup` region. -/
theorem groupLaw_chain_exact_full_dominates_exact (p : ℕ) [NeZero p]
    (U : Type*) [MeasurableSpace U] {n : ℕ}
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    Dominates
      (modularAddition_chain_exact_full_theoremFamily p U erm hn τ t δ hτ ht hτt hδ hδ1 m).toClaimSpec
      (modularAddition_chain_exact_theoremFamily p U erm hn τ t δ hτ ht hτt hδ hδ1 m).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hfull f hf => ?_⟩
  refine (measure_mono ?_).trans (hfull f hf)
  intro pair hpair
  refine ⟨hpair.1, hpair.2.1, hpair.2.2.1, fun hgood => ?_⟩
  rw [pairLinear_one_one] at hpair
  exact hpair.2.2.2 ⟨hgood.1, hgood.2.2⟩

/-- **Kernel-checked `Problems.Dominates` (`GroupLaw` ⪰ `ModularAddition` additive chain)**:
on the exact same `BatchSetup` region and three-test observation space, the exact group-law chain
certifies the singleton `{GroupLaw} ⊂ {IsAddHom}` plus the exact `2 * η + gap` distance bound to
`addTarget p`, strictly entailing the additive-map `NearDetTask {IsAddHom}` + `realRisk` chain. -/
theorem groupLaw_chain_exact_full_dominates_additive_threeTest (p : ℕ) [NeZero p]
    (U : Type*) [MeasurableSpace U] {n : ℕ}
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    Dominates
      (modularAddition_chain_exact_full_theoremFamily p U erm hn τ t δ hτ ht hτt hδ hδ1 m).toClaimSpec
      (modularAddition_threeTest_additive_theoremFamily p U erm hn τ t δ hτ ht hτt hδ hδ1 m).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hfull f hf => ?_⟩
  refine (measure_mono ?_).trans (hfull f hf)
  intro pair hpair
  refine ⟨hpair.1, hpair.2.1, hpair.2.2.1, fun hgood => hpair.2.2.2 ⟨?_, hgood.2.1⟩⟩
  exact ⟨f, hf, (distToSet_le (g := addTarget p) (addTarget_isAddHom p)).trans hgood.1⟩

end Dominance

end OpenTheory.Theorems.Instances.ModArith.Bridge.GroupLaw
