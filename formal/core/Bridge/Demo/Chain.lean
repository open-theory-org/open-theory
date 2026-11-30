import Bridge.Tester
import Bridge.Transfer
import Assumptions.Objective
import Assumptions.Sampling
import Assumptions.Architecture
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # The end-to-end chain: data → certified region → theorem → guarantee

This file composes the bridge with a T4 (statistics) theorem, for any local check and any finite
architecture. It is the generic part of the demos `Bridge.Demo.SparseParity` and
`Bridge.Demo.ModularAddition`.

* **Locate** (bridge, `locate_below`). A tester draws `m` IID queries of the unknown target `f`.
  If a local-to-global inequality `distToSet P f R ≤ c · rej Q check f` holds whenever the
  violation rate is below some `ρ` (BLR over `𝔽₂` has `ρ = ⊤`, BLR over `ℤ/p` has `ρ = 1/6`),
  then the tester accepts while `f` is farther than `c (τ + t)` from `R` with probability at most
  `exp (-2 m t²)`. This is `Bridge.locate` with the local-to-global hypothesis weakened to a
  threshold.
* **Learn** (T4 on the region `Near η R`, `erm_risk_le_of_near`). For a setting with noiseless
  task within `η` of a finite target set `R`, IID sampling, `0-1` loss and a finite architecture
  that realizes every target of `R`, an ERM over the architecture has population risk at most
  `η + 2 ε` except with probability `2 |Θ| exp (-2 n ε²)` (StatLean's finite-class uniform
  deviation, `finiteClass_measure_uniformDeviation_le`). `erm_risk_le_of_near_delta` is the
  same bound at confidence `1 - δ`: `ε = √(log (2 |Θ| / δ) / (2 n))`.
* **Chain** (`chain`). Queries and training sample are drawn independently (product law). With
  probability at least `1 - max (exp (-2 m t²)) δ`: the tester rejects, or the setting lies in
  `Near (c (τ + t)) R` **and** the ERM's risk is at most `c (τ + t) + 2 ε`.

The bound is a `max`, not a sum: the target is fixed, so either it is far from `R` (and the
tester rejects except with probability `exp (-2 m t²)`) or it is near `R` (and the learner
succeeds except with probability `δ`). No union bound is spent.

All hypotheses are atlas primitives: `Task.Deterministic`, `Sampling.IID`, `Objective.ZeroOne`,
`Architecture.Realizes`, `Assumptions.Near`. The learner is an ERM selector in StatLean's sense
(`IsERM`); the algorithm axis of the setting is not used. -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open scoped ENNReal

namespace OpenTheory.Bridge.Chain

open Assumptions

/-! ## Step 1: locate, with a local-to-global inequality valid below a rejection threshold -/

section Locate

variable {A B 𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
  {check : (A → B) → 𝒬 → Prop} {f : A → B} {τ t : ℝ}

/-- **`locate` below a threshold.** If `distToSet P f R ≤ c · rej` holds whenever the violation
rate of `f` is below `ρ`, and `τ + t ≤ ρ`, then the tester with threshold `τ` accepts while `f`
is farther than `c (τ + t)` from `R` with probability at most `exp (-2 m t²)`. With `ρ = ⊤` this
is `Bridge.locate_of_le`; with a finite real `ρ` it is `Bridge.locate_of_lt` (`Bridge.Instances`). -/
theorem locate_below [MeasurableSpace A] {P : Measure A} {R : Set (A → B)} {c ρ : ℝ≥0∞}
    (hL : rej Q check f < ρ → distToSet P f R ≤ c * rej Q check f)
    (hρ : ENNReal.ofReal (τ + t) ≤ ρ) (hE : MeasurableSet {q | ¬ check f q}) (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet P f R} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  by_cases hfar : c * ENNReal.ofReal (τ + t) < distToSet P f R
  · simp only [hfar, and_true]
    refine accept_le hE ht ?_ m
    by_contra hlt
    rw [not_le] at hlt
    have hfin : rej Q check f ≠ ⊤ := measure_ne_top Q {q | ¬ check f q}
    have hrej : rej Q check f < ENNReal.ofReal (τ + t) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt ENNReal.toReal_nonneg hlt)).mpr hlt
    have hle : distToSet P f R ≤ c * ENNReal.ofReal (τ + t) :=
      (hL (hrej.trans_le hρ)).trans (by gcongr)
    exact (hfar.trans_le hle).false
  · simp [hfar]

end Locate

/-! ## Step 2: ERM on a neighbourhood of a finite target set -/

section Learn

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- A noiseless task kernel is a Markov kernel. -/
theorem isMarkovKernel_of_deterministic {κ : Kernel X Y} {f : X → Y}
    (h : Task.Deterministic κ f) : IsMarkovKernel κ :=
  h.isMarkovKernel

/-- With a probability population and a noiseless task, the law of one example is a
probability measure. -/
theorem isProbabilityMeasure_law (s : Setting X Y Y Θ U n) [IsProbabilityMeasure s.population]
    {f : X → Y} (hf : Task.Deterministic s.task f) : IsProbabilityMeasure s.law := by
  have := isMarkovKernel_of_deterministic hf
  unfold Setting.law dataLaw
  infer_instance

/-- **Risk under the `0-1` loss** with a noiseless task: the disagreement rate of the model and
the target, `s.risk θ = taskDist P (f_θ) f`. -/
theorem risk_eq_taskDist [DecidableEq Y] (s : Setting X Y Y Θ U n)
    [IsFiniteMeasure s.population] {f : X → Y} (hf : Task.Deterministic s.task f)
    (hloss : Objective.ZeroOne s.loss) {θ : Θ} (hθ : Measurable (s.pointLoss θ)) :
    s.risk θ = (taskDist s.population (s.model θ) f).toReal :=
  s.risk_eq_taskDist hf hloss hθ

/-- The `0-1` loss takes values in `[0, 1]`. -/
theorem pointLoss_mem_Icc [DecidableEq Y] (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) (z : X × Y) :
    s.pointLoss θ z ∈ Set.Icc (0 : ℝ) 1 :=
  s.pointLoss_mem_Icc hloss θ z

/-- A finite target set at finite distance from `f` contains a closest target. -/
theorem exists_taskDist_le_of_near {s : Setting X Y Y Θ U n} {R : Set (X → Y)} (hR : R.Finite)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (hnear : s ∈ Near ε R) :
    ∃ f, Task.Deterministic s.task f ∧ ∃ g ∈ R, taskDist s.population f g ≤ ε := by
  obtain ⟨f, hf, hd⟩ := hnear
  have hne : R.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [distToSet_empty, top_le_iff] at hd
    exact hε hd
  obtain ⟨g, hgR, hgmin⟩ := Set.exists_min_image R (taskDist s.population f) hR hne
  exact ⟨f, hf, g, hgR, (le_iInf₂ hgmin : taskDist s.population f g ≤ _).trans hd⟩

/-- **T4 on `Near`: ERM over a finite architecture.** Let the task be noiseless and within `η` of
a finite target set `R` (`s ∈ Near η R`), every target of `R` be realized by the architecture,
the loss be `0-1` and the `n` examples IID. Then every ERM selector over the architecture has
population risk above `η + 2 ε` with probability at most `2 |Θ| exp (-2 n ε²)`. -/
theorem erm_risk_le_of_near [DecidableEq Y] [Fintype Θ] (s : Setting X Y Y Θ U n)
    [IsProbabilityMeasure s.population] (hS : Sampling.IID s.law s.sampling)
    (hloss : Objective.ZeroOne s.loss) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {η : ℝ} (hη : 0 ≤ η) (hnear : s ∈ Near (ENNReal.ofReal η) R)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    s.sampling {S | η + 2 * ε < s.risk (erm S)} ≤
      ENNReal.ofReal (2 * Fintype.card Θ * Real.exp (-2 * n * ε ^ 2)) := by
  obtain ⟨f, hf, g, hgR, hdg⟩ := exists_taskDist_le_of_near hR ENNReal.ofReal_ne_top hnear
  have := isProbabilityMeasure_law s hf
  obtain ⟨θ₀, hθ₀⟩ := hreal g hgR
  have hrisk₀ : risk s.law s.pointLoss θ₀ ≤ η := by
    change s.risk θ₀ ≤ η
    rw [risk_eq_taskDist s hf hloss (hmeas θ₀), hθ₀, taskDist_comm]
    exact ENNReal.toReal_le_of_le_ofReal hη hdg
  have hdev := finiteClass_measure_uniformDeviation_le (D := s.law) (ℓ := s.pointLoss)
    (Finset.univ : Finset Θ) (fun θ _ z => pointLoss_mem_Icc s hloss θ z)
    (fun θ _ => hmeas θ) hn hε
  rw [Finset.card_univ] at hdev
  rw [hS]
  refine (measure_mono fun S hS' => ?_).trans hdev
  simp only [Set.mem_ofPred_eq] at hS' ⊢
  by_contra! hall
  have h1 := abs_le.mp (hall (erm S) (Finset.mem_univ _))
  have h2 := abs_le.mp (hall θ₀ (Finset.mem_univ _))
  have h3 := (herm S).2 θ₀ trivial
  change η + 2 * ε < risk s.law s.pointLoss (erm S) at hS'
  linarith [h1.1, h2.2]

/-- The architecture is nonempty when it realizes a target of a nonempty neighbourhood. -/
theorem nonempty_of_near {s : Setting X Y Y Θ U n} {R : Set (X → Y)} (hR : R.Finite)
    (hreal : ∀ g ∈ R, Architecture.Realizes s.model g) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hnear : s ∈ Near ε R) : Nonempty Θ := by
  obtain ⟨-, -, g, hgR, -⟩ := exists_taskDist_le_of_near hR hε hnear
  obtain ⟨θ, -⟩ := hreal g hgR
  exact ⟨θ⟩

/-- The confidence form of `erm_risk_le_of_near`: with probability at least `1 - δ`, the ERM's
risk is at most `η + 2 √(log (2 |Θ| / δ) / (2 n))`. -/
theorem erm_risk_le_of_near_delta [DecidableEq Y] [Fintype Θ] (s : Setting X Y Y Θ U n)
    [IsProbabilityMeasure s.population] (hS : Sampling.IID s.law s.sampling)
    (hloss : Objective.ZeroOne s.loss) (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {η : ℝ} (hη : 0 ≤ η) (hnear : s ∈ Near (ENNReal.ofReal η) R)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S))
    (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {S | η + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < s.risk (erm S)} ≤
      ENNReal.ofReal δ := by
  have := nonempty_of_near hR hreal ENNReal.ofReal_ne_top hnear
  set N : ℝ := ((Fintype.card Θ : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log (2 * N / δ) with hL
  have hgt : 1 < 2 * N / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  have hLpos : 0 < L := Real.log_pos hgt
  have hε : 0 < √(L / (2 * n)) := Real.sqrt_pos.mpr (by positivity)
  refine (erm_risk_le_of_near s hS hloss hmeas hR hreal hη hnear erm herm hn hε).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [Real.sq_sqrt (by positivity)]
  have hexp : -2 * (n : ℝ) * (L / (2 * n)) = -L := by
    field_simp
  rw [hexp, Real.exp_neg, hL, Real.exp_log (by positivity)]
  field_simp
  rfl

end Learn

/-! ## Step 3: the chain -/

section Chain

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- **The chain: data → certified region → theorem → guarantee.**

A setting `s` has an unknown noiseless task `f`, IID sampling, the `0-1` loss and a finite
architecture `Θ` realizing every target of a finite set `R`. A local check satisfies
local-to-global for `R` with constant `c` below the rejection rate `ρ`. The tester draws `m` IID
queries `qs ~ Q`, the learner an independent IID training sample `S` of size `n` and returns
`erm S`.

Then, with probability at least `1 - max (exp (-2 m t²)) δ` over `(qs, S)`, either the tester
rejects, or `s ∈ Near (c (τ + t)) R` and
`risk (erm S) ≤ c (τ + t) + 2 √(log (2 |Θ| / δ) / (2 n))`. -/
theorem chain [DecidableEq Y] [Fintype Θ] (s : Setting X Y Y Θ U n)
    [IsProbabilityMeasure s.population] {f : X → Y} (hf : Task.Deterministic s.task f)
    (hS : Sampling.IID s.law s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} (hE : MeasurableSet {q | ¬ check f q})
    {c ρ : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : rej Q check f < ρ → distToSet s.population f R ≤ c * rej Q check f)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S))
    (hn : 1 ≤ n) {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hρ : ENNReal.ofReal (τ + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw Q m).prod s.sampling)
        {p | Accepts check f τ p.1 ∧
          ¬ (s ∈ Near (c * ENNReal.ofReal (τ + t)) R ∧
            s.risk (erm p.2) ≤
              c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  have := isProbabilityMeasure_law s hf
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  have hηeq : ENNReal.ofReal (c.toReal * (τ + t)) = c * ENNReal.ofReal (τ + t) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  by_cases hnear : s ∈ Near (c * ENNReal.ofReal (τ + t)) R
  · -- near the region: the learning guarantee fails with probability at most `δ`
    calc ((sampleLaw Q m).prod s.sampling) _
        ≤ ((sampleLaw Q m).prod s.sampling) (Set.univ ×ˢ {S | c.toReal * (τ + t) +
            2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < s.risk (erm S)}) :=
          measure_mono fun p hp => ⟨trivial, lt_of_not_ge fun h => hp.2 ⟨hnear, h⟩⟩
      _ = s.sampling {S | c.toReal * (τ + t) +
            2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < s.risk (erm S)} := by
          rw [Measure.prod_prod, measure_univ, one_mul]
      _ ≤ ENNReal.ofReal δ :=
          erm_risk_le_of_near_delta s hS hloss hmeas hR hreal (by positivity)
            (hηeq ▸ hnear) erm herm hn hδ hδ1
      _ ≤ _ := le_max_right _ _
  · -- far from the region: the tester accepts with probability at most `exp (-2 m t²)`
    have hfar : c * ENNReal.ofReal (τ + t) < distToSet s.population f R := by
      by_contra h
      exact hnear ⟨f, hf, not_lt.mp h⟩
    calc ((sampleLaw Q m).prod s.sampling) _
        ≤ ((sampleLaw Q m).prod s.sampling)
            ({qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) <
              distToSet s.population f R} ×ˢ Set.univ) :=
          measure_mono fun p hp => ⟨⟨hp.1, hfar⟩, trivial⟩
      _ = sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) <
              distToSet s.population f R} := by
          rw [Measure.prod_prod, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := locate_below hL hρ hE ht m
      _ ≤ _ := le_max_left _ _

end Chain

end OpenTheory.Bridge.Chain
