import Specs.Instances
import Specs.RateGap
import Specs.QuantizedMLP.Occam
import Specs.QuantizedMLP.PACBayes
import Assumptions.Sampling

/-!
# Specification guarantees on the assumption space

The specification guarantees of `Specs.Instances` phrased on the atlas assumption space: a claim's
statistical assumptions are a region of `Assumptions.Setting`, while its protocol and binding
assumptions lie outside the setting.
-/

open MeasureTheory ProbabilityTheory

namespace OpenTheory

/-- **`heldout-error` on a setting.** On every setting whose dataset is IID from its own law
(atlas primitive `iid`), the held-out certificate of a fixed parameter `θ` with a `{0,1}` loss is
`Sound`: the probability that the sample admits a count `k` and a bound `p` passing the exact
binomial test while the population error rate exceeds `p` is at most `δ`. -/
theorem heldOut_sound_setting {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] {n : ℕ} (s : Assumptions.Setting X Y O Θ U n)
    [IsProbabilityMeasure s.population] [IsMarkovKernel s.task]
    (hS : Assumptions.Sampling.IID s.law s.sampling) {θ : Θ}
    (h01 : ∀ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1) (hmeas : Measurable (s.pointLoss θ))
    (δ : ℝ) :
    Sound s.sampling
      (fun S (kp : ℕ × ℝ) => BinomialTail.numErrors s.pointLoss S θ ≤ kp.1 ∧ 0 ≤ kp.2 ∧
        BinomialTail.binomCdf n kp.1 kp.2 ≤ δ)
      (fun kp => (⟨.property fun θ z => s.pointLoss θ z = 1, .distribution inferInstance s.law,
        .meanLe kp.2⟩ : Spec Θ (X × Y)).Target θ) δ := by
  have : IsProbabilityMeasure s.law := by
    unfold Assumptions.Setting.law Assumptions.dataLaw
    infer_instance
  rw [hS]
  exact heldOut_sound (ℓ := s.pointLoss) (h := θ) (n := n) h01 hmeas δ s.law

/-! ## Occam & PAC-Bayes `Sound` bridges on IID settings -/

/-- **`occam-code-error` (`Sound` bridge).** Over `n ≥ 1` IID draws from any probability law `D`,
uniformly over every post-hoc chosen hypothesis `h` from a finite class `H` and bound `p` with
`empRisk + ε ≤ p`, the probability that the population error exceeds `p` is at most
`2 · |H| · exp(-2 n ε²)`. -/
theorem occamCode_sound {H Z : Type*} [Fintype H] [MeasurableSpace Z] {ℓ : H → Z → ℝ} {n : ℕ}
    (h01 : ∀ h z, ℓ h z = 0 ∨ ℓ h z = 1) (hmeas : ∀ h, Measurable (ℓ h))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (D : Measure Z) [IsProbabilityMeasure D] :
    Sound (StatLean.StatisticalLearning.sampleLaw D n)
      (fun s (hp : H × ℝ) => StatLean.StatisticalLearning.empRisk ℓ s hp.1 + ε ≤ hp.2)
      (fun hp => (⟨.property fun h z => ℓ h z = 1, .distribution ‹_› D, .meanLe hp.2⟩ :
        Spec H Z).Target hp.1)
      (2 * (Fintype.card H : ℝ) * Real.exp (-2 * n * ε ^ 2)) := by
  have hrange : ∀ h ∈ (Finset.univ : Finset H), ∀ z, ℓ h z ∈ Set.Icc (0 : ℝ) 1 := by
    intro h _ z
    rcases h01 h z with hz | hz <;> simp [hz]
  have hfin := StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le
    (D := D) (ℓ := ℓ) (Finset.univ : Finset H) hrange (fun h _ => hmeas h) hn hε
  simp only [Finset.mem_univ, true_and, Finset.card_univ] at hfin
  refine (measure_mono ?_).trans hfin
  rintro s ⟨⟨h, p⟩, hacc, hnot⟩
  simp only [Spec.target_meanLe_distribution, not_le] at hnot
  rw [← BinomialTail.risk_eq_measureReal (h01 h) (hmeas h)] at hnot
  refine ⟨h, ?_⟩
  have habs := neg_le_abs (StatLean.StatisticalLearning.empRisk ℓ s h -
    StatLean.StatisticalLearning.risk D ℓ h)
  change ε < |StatLean.StatisticalLearning.empRisk ℓ s h -
    StatLean.StatisticalLearning.risk D ℓ h|
  linarith

/-- **`occam-code-error` on a setting.** On every setting whose dataset is IID from its own law
(atlas primitive `iid`) with a finite parameter space and `{0,1}` loss, `occamCode_sound` holds
directly on `s.sampling`. -/
theorem occamCode_sound_setting {X Y O Θ U : Type*} [Fintype Θ]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : Assumptions.Setting X Y O Θ U n)
    [IsProbabilityMeasure s.population] [IsMarkovKernel s.task]
    (hS : Assumptions.Sampling.IID s.law s.sampling)
    (h01 : ∀ θ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1)
    (hmeas : ∀ θ, Measurable (s.pointLoss θ)) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Sound s.sampling
      (fun S (θp : Θ × ℝ) => StatLean.StatisticalLearning.empRisk s.pointLoss S θp.1 + ε ≤ θp.2)
      (fun θp => (⟨.property fun θ z => s.pointLoss θ z = 1, .distribution inferInstance s.law,
        .meanLe θp.2⟩ : Spec Θ (X × Y)).Target θp.1)
      (2 * (Fintype.card Θ : ℝ) * Real.exp (-2 * n * ε ^ 2)) := by
  have : IsProbabilityMeasure s.law := by
    unfold Assumptions.Setting.law Assumptions.dataLaw
    infer_instance
  rw [hS]
  exact occamCode_sound (ℓ := s.pointLoss) h01 hmeas hn hε s.law

/-- **`pacbayes-error` (`Sound` bridge).** Over `n > 0` IID draws from any probability law `D`,
for any fixed full-support prior `π` on a finite hypothesis space `H` and nonempty temperature
grid `T`, uniformly over post-hoc chosen `(h, t, B)` with `t ∈ T`, `0 < t`, `B ∈ [0, 1]`, and
Catoni's inequality satisfied, the probability that `h`'s population error exceeds `B` is at most
`δ`. -/
theorem pacBayes_sound {H Z : Type*} [Fintype H] [DecidableEq H] [MeasurableSpace Z]
    {ℓ : H → Z → ℝ} {π : H → ℝ} {n : ℕ}
    (h01 : ∀ h z, ℓ h z = 0 ∨ ℓ h z = 1) (hmeas : ∀ h, Measurable (ℓ h))
    (hπ : ∀ h, 0 < π h) (hπ1 : ∑ h, π h = 1) (hn : 0 < n)
    (T : Finset ℝ) (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (D : Measure Z) [IsProbabilityMeasure D] :
    Sound (StatLean.StatisticalLearning.sampleLaw D n)
      (fun s (θ : H × ℝ × ℝ) =>
        θ.2.1 ∈ T ∧ 0 < θ.2.1 ∧ θ.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        θ.2.1 * n * StatLean.StatisticalLearning.empRisk ℓ s θ.1 +
          PACBayes.kl (PACBayes.dirac θ.1) π + Real.log (1 / (δ / T.card)) ≤
          n * PACBayes.catoni θ.2.1 θ.2.2)
      (fun θ => (⟨.property fun h z => ℓ h z = 1, .distribution ‹_› D, .meanLe θ.2.2⟩ :
        Spec H Z).Target θ.1) δ := by
  have hrange : ∀ h z, ℓ h z ∈ Set.Icc (0 : ℝ) 1 := by
    intro h z
    rcases h01 h z with hz | hz <;> simp [hz]
  refine (measure_mono ?_).trans (PACBayes.catoni_grid (D := D) hrange hmeas hπ hπ1 n T hT hδ)
  rintro s ⟨⟨h, t, B⟩, ⟨htT, ht0, hBmem, hcat⟩, hnot⟩
  simp only [Spec.target_meanLe_distribution, not_le] at hnot
  rw [← BinomialTail.risk_eq_measureReal (h01 h) (hmeas h)] at hnot
  rw [Set.mem_iUnion₂]
  refine ⟨t, htT, PACBayes.dirac h, PACBayes.dirac_isDist h, ?_⟩
  rw [PACBayes.expect_dirac, PACBayes.expect_dirac]
  have hRmem : StatLean.StatisticalLearning.risk D ℓ h ∈ Set.Icc (0 : ℝ) 1 :=
    PACBayes.risk_mem hrange hmeas h
  have hmono : PACBayes.catoni t B < PACBayes.catoni t (StatLean.StatisticalLearning.risk D ℓ h) := by
    have hcoeff : 0 < 1 - Real.exp (-t) := by
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    have hbaseR := PACBayes.catoni_base_pos t hRmem
    have hbase_lt : 1 - (1 - Real.exp (-t)) * StatLean.StatisticalLearning.risk D ℓ h <
        1 - (1 - Real.exp (-t)) * B := by
      nlinarith
    unfold PACBayes.catoni
    linarith [Real.log_lt_log hbaseR hbase_lt]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : (n : ℝ) * PACBayes.catoni t B <
      (n : ℝ) * PACBayes.catoni t (StatLean.StatisticalLearning.risk D ℓ h) :=
    mul_lt_mul_of_pos_left hmono hnR
  linarith

/-- **`pacbayes-error` on a setting.** On every setting whose dataset is IID from its own law
(atlas primitive `iid`) with a finite parameter space and `{0,1}` loss, `pacBayes_sound` holds
directly on `s.sampling`. -/
theorem pacBayes_sound_setting {X Y O Θ U : Type*} [Fintype Θ] [DecidableEq Θ]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : Assumptions.Setting X Y O Θ U n)
    [IsProbabilityMeasure s.population] [IsMarkovKernel s.task]
    (hS : Assumptions.Sampling.IID s.law s.sampling) {π : Θ → ℝ}
    (h01 : ∀ θ z, s.pointLoss θ z = 0 ∨ s.pointLoss θ z = 1)
    (hmeas : ∀ θ, Measurable (s.pointLoss θ))
    (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1) (hn : 0 < n)
    (T : Finset ℝ) (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    Sound s.sampling
      (fun S (θtB : Θ × ℝ × ℝ) =>
        θtB.2.1 ∈ T ∧ 0 < θtB.2.1 ∧ θtB.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        θtB.2.1 * n * StatLean.StatisticalLearning.empRisk s.pointLoss S θtB.1 +
          PACBayes.kl (PACBayes.dirac θtB.1) π + Real.log (1 / (δ / T.card)) ≤
          n * PACBayes.catoni θtB.2.1 θtB.2.2)
      (fun θtB => (⟨.property fun θ z => s.pointLoss θ z = 1, .distribution inferInstance s.law,
        .meanLe θtB.2.2⟩ : Spec Θ (X × Y)).Target θtB.1) δ := by
  have : IsProbabilityMeasure s.law := by
    unfold Assumptions.Setting.law Assumptions.dataLaw
    infer_instance
  rw [hS]
  exact pacBayes_sound (ℓ := s.pointLoss) h01 hmeas hπ hπ1 hn T hT hδ s.law

/-! ## Design-based pool claims phrased through `DesignSampling.uniformPool` -/

/-- The pool target `(.pool N id, .meanLe p)` is equivalent to the `DesignSampling.uniformPool N`
distribution target. -/
theorem spec_target_pool_iff_uniformPool {N : ℕ} [NeZero N] (e : Fin N → Prop) (p : ℝ) :
    (⟨.property fun (_ : Unit) j => e j, .pool N id, .meanLe p⟩ : Spec Unit (Fin N)).Target () ↔
      (⟨.property fun (_ : Unit) j => e j,
        .distribution inferInstance (DesignSampling.uniformPool N), .meanLe p⟩ :
        Spec Unit (Fin N)).Target () := by
  rw [Spec.target_meanLe_pool, Spec.target_meanLe_distribution, DesignSampling.uniformPool_real,
    poolRate_eq_card]
  rfl

/-- **`pool-rate` on `DesignSampling.uniformPool`.** Phrased directly through atlas primitive
`design-based` (`OpenTheory.DesignSampling.uniformPool`). -/
theorem poolRate_sound_design {N n b : ℕ} [NeZero N] (e : Fin N → Prop) [DecidablePred e]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Sound (seedLaw n b)
      (fun seed (kp : ℕ × ℝ) =>
        PoolRate.Claim (fun i => decide (e (DesignSampling.derive seed i))) kp.1 kp.2 δ)
      (fun kp => (⟨.property fun (_ : Unit) j => e j,
        .distribution inferInstance (DesignSampling.uniformPool N), .meanLe kp.2⟩ :
        Spec Unit (Fin N)).Target ())
      ((1 + (N : ℝ) / 2 ^ b) ^ n * δ) := by
  have h := poolRate_sound (N := N) (n := n) (b := b) e hδ
  simpa only [← spec_target_pool_iff_uniformPool] using h

/-- **`judged-rate` on `DesignSampling.uniformPool`.** Phrased directly through atlas primitive
`design-based` (`OpenTheory.DesignSampling.uniformPool`). -/
theorem judgedRate_sound_design {N n m b : ℕ} [NeZero N] (eT eJ : Fin N → Prop) [DecidablePred eT]
    [DecidablePred eJ] (h : m ≤ n) {δJ δA : ℝ} (hJ : 0 ≤ δJ) (hA : 0 ≤ δA) :
    Sound (seedLaw n b)
      (fun s (ps : ℕ × ℕ × ℝ × ℝ) =>
        JudgedRate.Claim (fun i => decide (eJ (DesignSampling.derive s i)))
          (fun i => decide (JudgedRate.missed eT eJ
            (DesignSampling.derive (DesignSampling.prefixSeed h s) i)))
          ps.1 ps.2.1 ps.2.2.1 ps.2.2.2 δJ δA)
      (fun ps => (⟨.property fun (_ : Unit) j => eT j,
        .distribution inferInstance (DesignSampling.uniformPool N),
        .meanLe (ps.2.2.1 + ps.2.2.2)⟩ : Spec Unit (Fin N)).Target ())
      ((1 + (N : ℝ) / 2 ^ b) ^ n * δJ + (1 + (N : ℝ) / 2 ^ b) ^ m * δA) := by
  have hs := judgedRate_sound (N := N) (n := n) (m := m) (b := b) eT eJ h hJ hA
  simpa only [← spec_target_pool_iff_uniformPool] using hs

/-- **`judged-rate` (with false alarms) on `DesignSampling.uniformPool`.** -/
theorem judgedRate_alarms_sound_design {N n m b : ℕ} [NeZero N] (eT eJ : Fin N → Prop)
    [DecidablePred eT] [DecidablePred eJ] (h : m ≤ n) {δJ δA δB : ℝ}
    (hJ : 0 ≤ δJ) (hA : 0 ≤ δA) (hB : 0 ≤ δB) :
    Sound (seedLaw n b)
      (fun s (ps : (ℕ × ℕ × ℕ) × (ℝ × ℝ × ℝ)) =>
        JudgedRate.Claim (fun i => decide (eJ (DesignSampling.derive s i)))
          (fun i => decide (JudgedRate.missed eT eJ
            (DesignSampling.derive (DesignSampling.prefixSeed h s) i)))
          ps.1.1 ps.1.2.1 ps.2.1 ps.2.2.1 δJ δA ∧
        PoolRate.Claim (fun i => decide (JudgedRate.notAlarm eT eJ
          (DesignSampling.derive (DesignSampling.prefixSeed h s) i))) ps.1.2.2 ps.2.2.2 δB)
      (fun ps => (⟨.property fun (_ : Unit) j => eT j,
        .distribution inferInstance (DesignSampling.uniformPool N),
        .meanLe (ps.2.1 + ps.2.2.1 + ps.2.2.2 - 1)⟩ : Spec Unit (Fin N)).Target ())
      ((1 + (N : ℝ) / 2 ^ b) ^ n * δJ + (1 + (N : ℝ) / 2 ^ b) ^ m * (δA + δB)) := by
  have hs := judgedRate_alarms_sound (N := N) (n := n) (m := m) (b := b) eT eJ h hJ hA hB
  simpa only [← spec_target_pool_iff_uniformPool] using hs

/-- **`rate-gap` on `DesignSampling.uniformPool`.** Phrased directly through atlas primitive
`design-based` (`OpenTheory.DesignSampling.uniformPool`) via pushforward of `uniformPool NA` and
`uniformPool NB` onto `Fin NA ⊕ Fin NB`. -/
theorem gap_sound_design {NA NB nA nB b : ℕ} [NeZero NA] [NeZero NB]
    (eA : Fin NA → Prop) (eB : Fin NB → Prop) [DecidablePred eA] [DecidablePred eB]
    {δA δA' δB δB' : ℝ} (h1 : 0 ≤ δA) (h2 : 0 ≤ δA') (h3 : 0 ≤ δB) (h4 : 0 ≤ δB') :
    Sound (seedLaw (nA + nB) b)
      (fun s θ => RateGap.Claim eA eB s θ δA δA' δB δB')
      (fun θ => (⟨.property (RateGap.pairEvent eA eB),
        .pair (.distribution inferInstance ((DesignSampling.uniformPool NA).map Sum.inl))
          (.distribution inferInstance ((DesignSampling.uniformPool NB).map Sum.inr)),
        .gapLe (max (θ.pA + θ.qB - 1) (θ.pB + θ.qA - 1))⟩ :
        Spec Unit (Fin NA ⊕ Fin NB)).Target ())
      (RateGap.δTotal NA NB nA nB b δA δA' δB δB') := by
  refine RateGap.sound_of_bad h1 h2 h3 h4 fun _ θ hc hn => hc.sound.resolve_left fun hi => hn ?_
  obtain ⟨a1, a2, b1, b2⟩ := hi
  refine ⟨DesignSampling.poolRate eA, DesignSampling.poolRate eB, ?_, ?_,
    abs_sub_le_iff.2 ⟨le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩⟩
  · simp only [Observable.mean]
    congr 1
    have hms : MeasurableSet {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} :=
      ⟨trivial, trivial⟩
    have hpre : Sum.inl ⁻¹' {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} = {j | eA j} := by
      ext j; simp [RateGap.pairEvent]
    rw [Measure.real, Measure.map_apply_of_aemeasurable measurable_inl.aemeasurable hms, hpre,
      ← Measure.real, DesignSampling.uniformPool_real]
  · simp only [Observable.mean]
    congr 1
    have hms : MeasurableSet {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} :=
      ⟨trivial, trivial⟩
    have hpre : Sum.inr ⁻¹' {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} = {j | eB j} := by
      ext j; simp [RateGap.pairEvent]
    rw [Measure.real, Measure.map_apply_of_aemeasurable measurable_inr.aemeasurable hms, hpre,
      ← Measure.real, DesignSampling.uniformPool_real]

/-- **`rate-ratio` on `DesignSampling.uniformPool`.** Phrased directly through atlas primitive
`design-based` (`OpenTheory.DesignSampling.uniformPool`). -/
theorem ratio_sound_design {NA NB nA nB b : ℕ} [NeZero NA] [NeZero NB]
    (eA : Fin NA → Prop) (eB : Fin NB → Prop) [DecidablePred eA] [DecidablePred eB]
    {c δA δA' δB δB' : ℝ} (hc0 : 0 ≤ c)
    (h1 : 0 ≤ δA) (h2 : 0 ≤ δA') (h3 : 0 ≤ δB) (h4 : 0 ≤ δB') :
    Sound (seedLaw (nA + nB) b)
      (fun s θ => RateGap.Claim eA eB s θ δA δA' δB δB' ∧ c * θ.pB ≤ 1 - θ.qA)
      (fun _ => (⟨.property (RateGap.pairEvent eA eB),
        .pair (.distribution inferInstance ((DesignSampling.uniformPool NA).map Sum.inl))
          (.distribution inferInstance ((DesignSampling.uniformPool NB).map Sum.inr)),
        .ratioGe c⟩ : Spec Unit (Fin NA ⊕ Fin NB)).Target ())
      (RateGap.δTotal NA NB nA nB b δA δA' δB δB') := by
  refine RateGap.sound_of_bad h1 h2 h3 h4 fun _ θ ⟨hc, hcq⟩ hn =>
    hc.sound.resolve_left fun hi => hn ?_
  obtain ⟨a1, a2, b1, b2⟩ := hi
  refine ⟨DesignSampling.poolRate eA, DesignSampling.poolRate eB, ?_, ?_, ?_⟩
  · simp only [Observable.mean]
    congr 1
    have hms : MeasurableSet {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} :=
      ⟨trivial, trivial⟩
    have hpre : Sum.inl ⁻¹' {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} = {j | eA j} := by
      ext j; simp [RateGap.pairEvent]
    rw [Measure.real, Measure.map_apply_of_aemeasurable measurable_inl.aemeasurable hms, hpre,
      ← Measure.real, DesignSampling.uniformPool_real]
  · simp only [Observable.mean]
    congr 1
    have hms : MeasurableSet {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} :=
      ⟨trivial, trivial⟩
    have hpre : Sum.inr ⁻¹' {x : Fin NA ⊕ Fin NB | RateGap.pairEvent eA eB () x} = {j | eB j} := by
      ext j; simp [RateGap.pairEvent]
    rw [Measure.real, Measure.map_apply_of_aemeasurable measurable_inr.aemeasurable hms, hpre,
      ← Measure.real, DesignSampling.uniformPool_real]
  · calc c * DesignSampling.poolRate eB ≤ c * θ.pB := mul_le_mul_of_nonneg_left b2 hc0
      _ ≤ 1 - θ.qA := hcq
      _ ≤ DesignSampling.poolRate eA := a1

end OpenTheory
