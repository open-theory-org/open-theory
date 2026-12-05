import Specs.Basic
import StatLean.StatisticalLearning.Core.SampleLaw

/-!
# Inapplicable cells of the specification space

The cells of the specification space whose target is `False` (`Spec.Target` falls through to
`False`): a mean, rate or quantile over a region or a pair, and a gap or ratio over a single domain
or over a pair containing a region. `specs/coverage.md` marks these cells `n/a` and cites the
lemmas below (`tests/regression/check_specs.py`).
-/

open MeasureTheory

namespace OpenTheory

private theorem mean_region {M X : Type*} (o : Observable M X) (m : M) (R : Set X) :
    o.mean m (.region R) = none := rfl

private theorem mean_pair {M X : Type*} (o : Observable M X) (m : M) (d₁ d₂ : Domain X) :
    o.mean m (.pair d₁ d₂) = none := rfl

private theorem excess_region {M X : Type*} (o : Observable M X) (m : M) (t : ℝ) (R : Set X) :
    o.excess m t (.region R) = none := rfl

private theorem excess_pair {M X : Type*} (o : Observable M X) (m : M) (t : ℝ) (d₁ d₂ : Domain X) :
    o.excess m t (.pair d₁ d₂) = none := rfl

/-- A region has no mean, so `meanLe` over a region has target `False`. -/
theorem Spec.not_target_meanLe_region {M X : Type*} (o : Observable M X) (R : Set X) (a : ℝ)
    (m : M) : ¬ (⟨o, .region R, .meanLe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A pair of domains has no single mean, so `meanLe` over a pair has target `False`. -/
theorem Spec.not_target_meanLe_pair {M X : Type*} (o : Observable M X) (d₁ d₂ : Domain X) (a : ℝ)
    (m : M) : ¬ (⟨o, .pair d₁ d₂, .meanLe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_pair]

/-- A region has no mean, so `meanGe` over a region has target `False`. -/
theorem Spec.not_target_meanGe_region {M X : Type*} (o : Observable M X) (R : Set X) (a : ℝ)
    (m : M) : ¬ (⟨o, .region R, .meanGe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A pair of domains has no single mean, so `meanGe` over a pair has target `False`. -/
theorem Spec.not_target_meanGe_pair {M X : Type*} (o : Observable M X) (d₁ d₂ : Domain X) (a : ℝ)
    (m : M) : ¬ (⟨o, .pair d₁ d₂, .meanGe a⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_pair]

/-- A region has no quantile, so `quantileLe` over a region has target `False`. -/
theorem Spec.not_target_quantileLe_region {M X : Type*} (o : Observable M X) (R : Set X) (α t : ℝ)
    (m : M) : ¬ (⟨o, .region R, .quantileLe α t⟩ : Spec M X).Target m := by
  simp [Spec.Target, excess_region]

/-- A pair of domains has no single quantile, so `quantileLe` over a pair has target `False`. -/
theorem Spec.not_target_quantileLe_pair {M X : Type*} (o : Observable M X) (d₁ d₂ : Domain X)
    (α t : ℝ) (m : M) : ¬ (⟨o, .pair d₁ d₂, .quantileLe α t⟩ : Spec M X).Target m := by
  simp [Spec.Target, excess_pair]

/-- A gap compares two domains, so `gapLe` over a region has target `False`. -/
theorem Spec.not_target_gapLe_region {M X : Type*} (o : Observable M X) (R : Set X) (ε : ℝ)
    (m : M) : ¬ (⟨o, .region R, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A gap compares two domains, so `gapLe` over a single pool has target `False`. -/
theorem Spec.not_target_gapLe_pool {M X : Type*} (o : Observable M X) (N : ℕ) (item : Fin N → X)
    (ε : ℝ) (m : M) : ¬ (⟨o, .pool N item, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A gap compares two domains, so `gapLe` over a single distribution has target `False`. -/
theorem Spec.not_target_gapLe_distribution {M X : Type*} [σ : MeasurableSpace X]
    (o : Observable M X) (D : Measure X) (ε : ℝ) (m : M) :
    ¬ (⟨o, .distribution σ D, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A ratio compares two domains, so `ratioGe` over a region has target `False`. -/
theorem Spec.not_target_ratioGe_region {M X : Type*} (o : Observable M X) (R : Set X) (c : ℝ)
    (m : M) : ¬ (⟨o, .region R, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A ratio compares two domains, so `ratioGe` over a single pool has target `False`. -/
theorem Spec.not_target_ratioGe_pool {M X : Type*} (o : Observable M X) (N : ℕ) (item : Fin N → X)
    (c : ℝ) (m : M) : ¬ (⟨o, .pool N item, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A ratio compares two domains, so `ratioGe` over a single distribution has target `False`. -/
theorem Spec.not_target_ratioGe_distribution {M X : Type*} [σ : MeasurableSpace X]
    (o : Observable M X) (D : Measure X) (c : ℝ) (m : M) :
    ¬ (⟨o, .distribution σ D, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target]

/-- A region has no mean, so `gapLe` on a pair whose left domain is a region has target `False`. -/
theorem Spec.not_target_gapLe_pair_region_left {M X : Type*} (o : Observable M X) (R : Set X)
    (d : Domain X) (ε : ℝ) (m : M) :
    ¬ (⟨o, .pair (.region R) d, .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A region has no mean, so `gapLe` on a pair whose right domain is a region has target `False`. -/
theorem Spec.not_target_gapLe_pair_region_right {M X : Type*} (o : Observable M X) (d : Domain X)
    (R : Set X) (ε : ℝ) (m : M) :
    ¬ (⟨o, .pair d (.region R), .gapLe ε⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A region has no mean, so `ratioGe` on a pair whose left domain is a region has target `False`. -/
theorem Spec.not_target_ratioGe_pair_region_left {M X : Type*} (o : Observable M X) (R : Set X)
    (d : Domain X) (c : ℝ) (m : M) :
    ¬ (⟨o, .pair (.region R) d, .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-- A region has no mean, so `ratioGe` on a pair whose right domain is a region has target `False`. -/
theorem Spec.not_target_ratioGe_pair_region_right {M X : Type*} (o : Observable M X) (d : Domain X)
    (R : Set X) (c : ℝ) (m : M) :
    ¬ (⟨o, .pair d (.region R), .ratioGe c⟩ : Spec M X).Target m := by
  simp [Spec.Target, mean_region]

/-! ## Statistically impossible cells from finite IID samples

`(property, distribution, all)` and `(quantity, distribution, all)` are meaningful formal targets
(`∀ᵐ x ∂D, H x`), so they are not `n/a`, but they are provably uncheckable from any finite IID
sample at any confidence level `δ < 1`: for any sample size `n` and any `δ < 1`, there exists a
probability law `D` on `Bool` violating `Target` (`D {false} = p > 0`) on which an IID sample of
size `n` is all-`true` with probability `(1 - p) ^ n > δ`. Thus any finite-sample checker that
accepts the all-`true` sample violates `Sound` at level `δ` on `D`. -/

private noncomputable def bernoulliFailLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false

private theorem bernoulliFailLaw_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliFailLaw p) := by
  constructor
  simp [bernoulliFailLaw, ← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0]

private theorem bernoulliFailLaw_singleton_true {p : ℝ} :
    bernoulliFailLaw p {true} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliFailLaw]

private theorem bernoulliFailLaw_singleton_false {p : ℝ} :
    bernoulliFailLaw p {false} = ENNReal.ofReal p := by
  simp [bernoulliFailLaw]

private theorem exists_pow_gt {n : ℕ} {δ : ℝ} (hδ : δ < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ δ < (1 - p) ^ n := by
  have hcont : Continuous (fun p : ℝ => (1 - p) ^ n) := by fun_prop
  have hlim : Filter.Tendsto (fun p : ℝ => (1 - p) ^ n) (nhds 0) (nhds ((1 - (0 : ℝ)) ^ n)) :=
    hcont.continuousAt
  simp only [sub_zero, one_pow] at hlim
  have hev := hlim.eventually (Ioi_mem_nhds hδ)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨min (r / 2) (1 / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  apply hball
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

private theorem sampleLaw_all_true_bernoulli (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    @StatLean.StatisticalLearning.sampleLaw Bool _ (bernoulliFailLaw p) n
      {s : Fin n → Bool | ∀ i, s i = true} = ENNReal.ofReal ((1 - p) ^ n) := by
  have : IsProbabilityMeasure (bernoulliFailLaw p) := bernoulliFailLaw_isProb hp0 hp1
  have hpi : {s : Fin n → Bool | ∀ i, s i = true} =
      Set.pi Set.univ (fun _ : Fin n => ({true} : Set Bool)) := by
    ext s; simp
  rw [hpi, StatLean.StatisticalLearning.sampleLaw, Measure.pi_pi]
  simp only [bernoulliFailLaw_singleton_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (sub_nonneg.2 hp1)]

/-- **`(property, distribution, all)` is sample-untestable at any `δ < 1`.** For every sample size
`n` and `δ < 1`, there is a probability law `D` on `Bool` where `Target` fails (`D {false} > 0`),
yet any finite-sample checker accepting the all-`true` sample violates `Sound` at level `δ`. -/
theorem Spec.distribution_all_sample_untestable_property (n : ℕ) {δ : ℝ} (hδ : δ < 1)
    (accepts : (Fin n → Bool) → Unit → Prop) (hacc : accepts (fun _ => true) ()) :
    ∃ (D : Measure Bool), IsProbabilityMeasure D ∧
      ¬ (⟨.property (fun (_ : Unit) (b : Bool) => b = true), .distribution inferInstance D, .all⟩ :
        Spec Unit Bool).Target () ∧
      ¬ Sound (StatLean.StatisticalLearning.sampleLaw D n) accepts
          (fun _ => (⟨.property (fun (_ : Unit) (b : Bool) => b = true),
            .distribution inferInstance D, .all⟩ : Spec Unit Bool).Target ()) δ := by
  obtain ⟨p, hp0, hp1, hpow⟩ := exists_pow_gt (n := n) hδ
  refine ⟨bernoulliFailLaw p, bernoulliFailLaw_isProb hp0.le hp1.le, ?_, ?_⟩
  · intro htarget
    change ∀ᵐ b ∂(bernoulliFailLaw p), b = true at htarget
    rw [ae_iff] at htarget
    have hset : {b : Bool | ¬ b = true} = {false} := by ext b; cases b <;> simp
    rw [hset, bernoulliFailLaw_singleton_false] at htarget
    have hpos : (0 : ENNReal) < ENNReal.ofReal p := ENNReal.ofReal_pos.2 hp0
    exact hpos.ne' htarget
  · intro hsound
    have hfail : ¬ (⟨.property (fun (_ : Unit) (b : Bool) => b = true),
        .distribution inferInstance (bernoulliFailLaw p), .all⟩ : Spec Unit Bool).Target () := by
      intro htarget
      change ∀ᵐ b ∂(bernoulliFailLaw p), b = true at htarget
      rw [ae_iff] at htarget
      have hset : {b : Bool | ¬ b = true} = {false} := by ext b; cases b <;> simp
      rw [hset, bernoulliFailLaw_singleton_false] at htarget
      exact (ENNReal.ofReal_pos.2 hp0).ne' htarget
    have hsub : {s : Fin n → Bool | ∀ i, s i = true} ⊆
        {s | ∃ θ : Unit, accepts s θ ∧ ¬ (⟨.property (fun (_ : Unit) (b : Bool) => b = true),
          .distribution inferInstance (bernoulliFailLaw p), .all⟩ : Spec Unit Bool).Target ()} := by
      intro s hs
      have hseq : s = fun _ => true := funext hs
      exact ⟨(), hseq ▸ hacc, hfail⟩
    have hle : ENNReal.ofReal ((1 - p) ^ n) ≤ ENNReal.ofReal δ := by
      rw [← sampleLaw_all_true_bernoulli n hp0.le hp1.le]
      exact (measure_mono hsub).trans hsound
    have hpow_pos : 0 < (1 - p) ^ n := pow_pos (sub_pos.2 hp1) n
    by_cases hδ0 : 0 ≤ δ
    · have hle' : (1 - p) ^ n ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ0).1 hle
      linarith
    · rw [ENNReal.ofReal_eq_zero.2 (le_of_not_ge hδ0), nonpos_iff_eq_zero] at hle
      exact (ENNReal.ofReal_pos.2 hpow_pos).ne' hle

/-- **`(quantity, distribution, all)` is sample-untestable at any `δ < 1`.** Identical finite-sample
impossibility for `[0, 1]`-valued quantities (`Q () b = if b then 1 else 0`). -/
theorem Spec.distribution_all_sample_untestable_quantity (n : ℕ) {δ : ℝ} (hδ : δ < 1)
    (accepts : (Fin n → Bool) → Unit → Prop) (hacc : accepts (fun _ => true) ()) :
    ∃ (D : Measure Bool), IsProbabilityMeasure D ∧
      ¬ (⟨.quantity (fun (_ : Unit) (b : Bool) => if b then 1 else 0),
        .distribution inferInstance D, .all⟩ : Spec Unit Bool).Target () ∧
      ¬ Sound (StatLean.StatisticalLearning.sampleLaw D n) accepts
          (fun _ => (⟨.quantity (fun (_ : Unit) (b : Bool) => if b then 1 else 0),
            .distribution inferInstance D, .all⟩ : Spec Unit Bool).Target ()) δ := by
  obtain ⟨D, hD, hfail, hnot⟩ :=
    Spec.distribution_all_sample_untestable_property n hδ accepts hacc
  have heq : (⟨.quantity (fun (_ : Unit) (b : Bool) => if b then 1 else 0),
      .distribution inferInstance D, .all⟩ : Spec Unit Bool).Target () ↔
      (⟨.property (fun (_ : Unit) (b : Bool) => b = true),
      .distribution inferInstance D, .all⟩ : Spec Unit Bool).Target () := by
    simp [Spec.Target, Domain.All, Observable.Holds]
  refine ⟨D, hD, fun h => hfail (heq.1 h), fun hs => hnot ?_⟩
  simpa only [Sound, heq] using hs

end OpenTheory
