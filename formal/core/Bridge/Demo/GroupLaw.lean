import Bridge.Demo.ModularAddition

/-! # Sampled identification of the modular group law

Two shift-vote tests strengthen the additive bridge to the atlas task primitive
`Task.GroupLaw`. All three tests are applied to a fixed noiseless target. -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Bridge.Demo
open Assumptions

variable {p : ℕ} [NeZero p]

/-- A shift votes for the prescribed label of the generator. -/
def generatorCheck (x : ZMod p × ZMod p) (f : ZMod p × ZMod p → ZMod p)
    (y : ZMod p × ZMod p) : Prop :=
  LinearityZMod.vote f x y = 1

/-- An acceptance at violation threshold `1/2 - t` is rare when the vote lacks a majority. -/
theorem generator_accept_le (f : ZMod p × ZMod p → ZMod p) (x : ZMod p × ZMod p)
    {t : ℝ} (ht : 0 ≤ t) (hx : LinearityZMod.voteRate f x 1 ≤ 1 / 2) (m : ℕ) :
    sampleLaw (uniformOn Set.univ) m {qs | Accepts (generatorCheck x) f (1 / 2 - t) qs} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  classical
  let E := {y | generatorCheck x f y}
  let D := uniformOn (Set.univ : Set (ZMod p × ZMod p))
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

/-- Independent batches of `m` queries for additivity and the two generator votes. -/
def groupLawQueryLaw (p : ℕ) [NeZero p] (m : ℕ) :
    Measure ((Fin m → (ZMod p × ZMod p) × (ZMod p × ZMod p)) ×
      (Fin m → ZMod p × ZMod p) × (Fin m → ZMod p × ZMod p)) :=
  (sampleLaw (uniformOn Set.univ) m).prod
    ((sampleLaw (uniformOn Set.univ) m).prod (sampleLaw (uniformOn Set.univ) m))

/-- For a fixed target the far-and-accept event costs one Hoeffding tail. If either vote
lacks a majority, its own test controls the event. Otherwise additivity controls it. -/
theorem locate_groupLaw (f : ZMod p × ZMod p → ZMod p)
    {τ t : ℝ} (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (m : ℕ) :
    groupLawQueryLaw p m
      {qs | Accepts linearityCheck f τ qs.1 ∧
        Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
        Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2 ∧
        ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
          taskDist (uniformOn Set.univ) f (Instances.ModularAddition.target p)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have hset : {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g} =
      {Instances.ModularAddition.target p} := by
    ext g
    rfl
  have hdist : distToSet (uniformOn Set.univ) f {g | Task.GroupLaw g} =
      taskDist (uniformOn Set.univ) f (Instances.ModularAddition.target p) := by
    rw [hset]
    simp [distToSet]
  unfold groupLawQueryLaw
  by_cases h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1
  · by_cases h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1
    · have h := locate_modularAddition f h₁ h₂ ht hτt m
      rw [hdist] at h
      refine (measure_mono (t := {qs | Accepts linearityCheck f τ qs ∧
        ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
          taskDist (uniformOn Set.univ) f (Instances.ModularAddition.target p)} ×ˢ Set.univ)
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

/-- The three-test T4 chain bounds the learned function's distance to the exact law.
The radius is twice the certified target error plus the finite-class estimation term.
Any parameter whose distance to the law exceeds that radius is excluded. -/
theorem modularAddition_chain_exact {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : Setting (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.task f) (hS : Sampling.IID s.law s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    let η := (3 - Real.sqrt 5) / 2 * (τ + t)
    let gap := 2 * √(Real.log (2 * Fintype.card (ZMod p × ZMod p) / δ) / (2 * n))
    ((groupLawQueryLaw p m).prod s.sampling)
      {q | Accepts linearityCheck f τ q.1.1 ∧
        Accepts (generatorCheck (1, 0)) f (1 / 2 - t) q.1.2.1 ∧
        Accepts (generatorCheck (0, 1)) f (1 / 2 - t) q.1.2.2 ∧
        ¬ (taskDist s.population f (pairLinear (1, 1)) ≤ ENNReal.ofReal η ∧
          taskDist s.population (pairLinear (erm q.2)) (pairLinear (1, 1)) ≤
            ENNReal.ofReal (2 * η + gap))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  intro η gap
  have hκ : 0 ≤ (3 - Real.sqrt 5) / 2 := by
    have : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hη : 0 ≤ η := mul_nonneg hκ (add_nonneg hτ ht)
  have hgap : 0 ≤ gap := by dsimp [gap]; positivity
  have : IsProbabilityMeasure s.population := hP.probability
  have := Chain.isProbabilityMeasure_law s hf
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  have : IsProbabilityMeasure (groupLawQueryLaw p m) := by unfold groupLawQueryLaw; infer_instance
  let law := pairLinear (p := p) (1, 1)
  by_cases hclose : taskDist s.population f law ≤ ENNReal.ofReal η
  · have hnear : s ∈ Near (ENNReal.ofReal η) ({law} : Set (_ → _)) :=
      ⟨f, hf, (distToSet_le (by simp)).trans hclose⟩
    have hlearn := Chain.erm_risk_le_of_near_delta s hS hloss
      (fun θ => measurable_of_countable _) (Set.finite_singleton law)
      (by
        intro g hg
        rw [Set.mem_singleton_iff] at hg
        exact ⟨(1, 1), hmodel ▸ hg.symm⟩)
      hη hnear erm herm hn hδ hδ1
    refine (measure_mono (t := Set.univ ×ˢ {S | η + gap < s.risk (erm S)})
      (fun q hq => ⟨trivial, ?_⟩)).trans ?_
    · change η + gap < s.risk (erm q.2)
      apply lt_of_not_ge
      intro hrisk
      refine hq.2.2.2 ⟨hclose, ?_⟩
      have hd : taskDist s.population (pairLinear (erm q.2)) f ≤ ENNReal.ofReal (η + gap) := by
        rw [Chain.risk_eq_taskDist s hf hloss (measurable_of_countable _), hmodel] at hrisk
        exact (ENNReal.le_ofReal_iff_toReal_le
          ((taskDist_le_one _ _).trans_lt ENNReal.one_lt_top).ne (add_nonneg hη hgap)).mpr hrisk
      refine (taskDist_triangle _ _ _ _).trans ((add_le_add hd hclose).trans ?_)
      rw [← ENNReal.ofReal_add (add_nonneg hη hgap) hη]
      rw [show η + gap + η = 2 * η + gap by ring]
    · rw [Measure.prod_prod, measure_univ, one_mul]
      exact hlearn.trans (le_max_right _ _)
  · have hloc := locate_groupLaw f ht hτt m
    rw [← ENNReal.ofReal_mul hκ, ← pairLinear_one_one, ← hP] at hloc
    refine (measure_mono (t := {qs | Accepts linearityCheck f τ qs.1 ∧
      Accepts (generatorCheck (1, 0)) f (1 / 2 - t) qs.2.1 ∧
      Accepts (generatorCheck (0, 1)) f (1 / 2 - t) qs.2.2 ∧
      ENNReal.ofReal η < taskDist s.population f law} ×ˢ Set.univ)
      (fun q hq => ⟨⟨hq.1, hq.2.1, hq.2.2.1, lt_of_not_ge hclose⟩, trivial⟩)).trans ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact hloc.trans (le_max_left _ _)

end OpenTheory.Bridge.Demo
