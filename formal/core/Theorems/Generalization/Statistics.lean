import Objects.Setup
import Objects.Derived
import Assumptions.Lattice
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Learner.Architecture
import Foundations.Probability.BinomialTail
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.PACBayes
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # Core IID Statistical Generalization Bounds & Binomial Occam Theory

Layer 5 (`Theorems.Generalization.Statistics`) consolidates the classical IID statistical
generalization bounds and the countable-class binomial Occam theorem directly onto the Stage 2
spine (`Objects.Setup.BatchSetup`, `Objects.Derived.{dataLaw, pointLossReal, realRisk,
realEmpRisk}`, `Assumptions.World.Sampling.IID`, `Assumptions.Learner.Objective.{Bounded01,
ZeroOne}`, `Assumptions.Learner.Architecture.{FiniteClass, CountableClass}`,
`Foundations.Probability.BinomialTail`, `Problems.Guarantees`, and `Problems.Dominance`):

1. **Exact binomial held-out count law** (`sampling_count_le`, `samplingCountExactFamily`);
2. **Finite-class Hoeffding uniform deviation** in both tail (`uniformDeviation_le`),
   `Problems.ProbBound` (`uniformDeviation_probBound`), and `Problems.ExpBound`
   (`uniformDeviation_expBound`) forms, with kernel-checked quantifier dominance `ℙ ⪰ 𝔼`
   (`uniformDeviationProbBound_dominates_expBound`);
3. **Catoni PAC-Bayes** on `BatchSetup` (both general-space `PACBayesUniform` and finite
   discrete-vector forms, delegating to `Theorems.Generalization.PACBayes`);
4. **Countable-class binomial Occam bound** (`occamEvent`, `occam_binomial`, `mem_occamEvent`,
   reusing `Foundations.Probability.BinomialTail` and Kraft weight helpers
   `tsum_sigma_mul_le_one` / `uniformWeight` / `tsum_uniformWeight`), together with its
   finite-class uniform-weight specialization and kernel-checked dominance
   `occamBinomial_dominates_finiteUniform`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.BinomialTail OpenTheory.Foundations.Probability
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems OpenTheory.Theorems.Generalization.PACBayes
open scoped ENNReal BigOperators

namespace OpenTheory.Theorems.Generalization.Statistics

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-! ## 1. Pointwise Loss Bridge Lemmas -/

/-- Under `Objective.ZeroOne s.loss`, `pointLossReal s θ z` takes values in `{0, 1}` only. -/
theorem pointLossReal_zero_or_one [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) (z : X × Y) :
    pointLossReal s θ z = 0 ∨ pointLossReal s θ z = 1 := by
  unfold Objective.ZeroOne at hloss
  simp only [pointLossReal, pointLoss, hloss]
  split_ifs <;> simp

/-- Under `Objective.Bounded01 s.loss`, `pointLossReal s θ z ∈ [0, 1]`. -/
theorem pointLossReal_mem_Icc (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 :=
  PACBayes.pointLossReal_mem_Icc s hloss θ z

/-! ## 2. Exact Binomial Law & Finite-Class Hoeffding Uniform Deviation -/

/-- **Exact binomial law of a held-out count**: on IID data, the number of examples in a
measurable event `E` is distributed as `Binomial(n, (dataLaw s).real E)`. -/
theorem sampling_count_le (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) {E : Set (X × Y)} (hE : MeasurableSet E) (k : ℕ) :
    s.sampling {d | count E d ≤ k} =
      ENNReal.ofReal (binomCdf n k ((dataLaw s).real E)) := by
  rw [hS]
  exact sampleLaw_count_le hE k

/-- **Finite-class Hoeffding uniform deviation bound**: on IID data with a `[0, 1]`-bounded loss
and a finite hypothesis class, every parameter's empirical risk stays within `ε` of its population
risk except with probability at most `2 |Θ| exp (-2 n ε²)`. -/
theorem uniformDeviation_le (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    s.sampling {d | ∃ θ, ε < |realEmpRisk s d θ - realRisk s θ|} ≤
      ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)) := by
  have : Finite Θ := hfin
  have : Fintype Θ := Fintype.ofFinite Θ
  have h := finiteClass_measure_uniformDeviation_le (D := dataLaw s) (ℓ := pointLossReal s)
    (Finset.univ : Finset Θ) (fun θ _ z => pointLossReal_mem_Icc s hloss θ z)
    (fun θ _ => hmeas θ) hn hε
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  rw [hS]
  refine (measure_mono fun d hd => ?_).trans h
  obtain ⟨θ, hθ⟩ := hd
  exact ⟨θ, Finset.mem_univ _, hθ⟩

/-- Supremum absolute empirical-vs-population risk deviation over `Θ` in `ℝ≥0∞`. -/
def supAbsDev (s : BatchSetup X Y O Θ U n) (d : Fin n → X × Y) : ℝ≥0∞ :=
  ⨆ θ : Θ, ENNReal.ofReal |realEmpRisk s d θ - realRisk s θ|

theorem supAbsDev_le_one (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hloss : Objective.Bounded01 s.loss) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (d : Fin n → X × Y) :
    supAbsDev s d ≤ 1 := by
  refine iSup_le fun θ => ?_
  have hrange : ∀ θ' z, pointLossReal s θ' z ∈ Set.Icc (0 : ℝ) 1 :=
    pointLossReal_mem_Icc s hloss
  have hrisk : realRisk s θ ∈ Set.Icc (0 : ℝ) 1 :=
    PACBayes.risk_mem (D := dataLaw s) hrange hmeas θ
  have hemp : realEmpRisk s d θ ∈ Set.Icc (0 : ℝ) 1 := by
    unfold realEmpRisk StatLean.StatisticalLearning.empRisk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsum := PACBayes.sum_loss_mem hrange d θ
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum.1, ?_⟩
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, pointLossReal s θ (d i)
          ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum.2 (inv_nonneg.mpr hn_pos.le)
        _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have habs : |realEmpRisk s d θ - realRisk s θ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hrisk.1, hrisk.2, hemp.1, hemp.2]
  calc ENNReal.ofReal |realEmpRisk s d θ - realRisk s θ|
      ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal habs
    _ = 1 := ENNReal.ofReal_one

/-- `Problems.ProbBound` form of finite-class Hoeffding uniform deviation. -/
theorem uniformDeviation_probBound (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ProbBound s.sampling (supAbsDev s) (ENNReal.ofReal ε)
      (ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2))) := by
  unfold ProbBound
  have heq : {d | ENNReal.ofReal ε < supAbsDev s d} =
      {d | ∃ θ, ε < |realEmpRisk s d θ - realRisk s θ|} := by
    ext d
    simp only [Set.mem_ofPred_eq, supAbsDev, lt_iSup_iff]
    refine exists_congr fun θ => ?_
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le
  rw [heq]
  exact uniformDeviation_le s hS hloss hfin hmeas hn hε

/-- `Problems.ExpBound` corollary derived from `uniformDeviation_probBound` via
`Problems.probBound_implies_expBound_of_bounded` (`ℙ ⪰ 𝔼`). -/
theorem uniformDeviation_expBound (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hfin : Architecture.FiniteClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ExpBound s.sampling (supAbsDev s)
      (ENNReal.ofReal ε + ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2))) := by
  have : Finite Θ := hfin
  have : Countable Θ := Finite.to_countable
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  have hmeas_set : MeasurableSet {d | ENNReal.ofReal ε < supAbsDev s d} := by
    have heq : {d | ENNReal.ofReal ε < supAbsDev s d} =
        ⋃ θ : Θ, {d | ε < |realEmpRisk s d θ - realRisk s θ|} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, supAbsDev, lt_iSup_iff]
      refine exists_congr fun θ => ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le
    rw [heq]
    refine MeasurableSet.iUnion fun θ => ?_
    have hemp_meas : Measurable (fun d : Fin n → X × Y => realEmpRisk s d θ) := by
      unfold realEmpRisk StatLean.StatisticalLearning.empRisk
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        (hmeas θ).comp (measurable_pi_apply i))
    have habs_meas : Measurable (fun d : Fin n → X × Y => |realEmpRisk s d θ - realRisk s θ|) :=
      (hemp_meas.sub measurable_const).abs
    exact measurableSet_lt measurable_const habs_meas
  have hexp := probBound_implies_expBound_of_bounded s.sampling hmeas_set
    (supAbsDev_le_one s hloss hmeas) (uniformDeviation_probBound s hS hloss hfin hmeas hn hε)
  simpa only [one_mul] using hexp

/-! ## 3. Catoni PAC-Bayes on `BatchSetup` -/

/-- General measurable-space Catoni PAC-Bayes on `BatchSetup` inhabiting `Problems.PACBayesUniform`. -/
theorem catoni_pacBayes_setup [MeasurableSpace Θ] (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hmeas : Measurable (fun p : Θ × (X × Y) => pointLossReal s p.1 p.2))
    (prior : Measure Θ) [IsProbabilityMeasure prior] (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    PACBayesUniform s prior (catoniDivergence n t) (catoniSlack δ) (ENNReal.ofReal δ) :=
  PACBayes.catoni_pacBayes_uniform s hS hloss hmeas prior t hδ

/-- Finite-class discrete-vector Catoni PAC-Bayes on `BatchSetup`. -/
theorem catoni_pacBayes [Fintype Θ] (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {π : Θ → ℝ} (hπ : ∀ θ, 0 < π θ) (hπ1 : ∑ θ, π θ = 1)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    s.sampling (PACBayes.finiteBadEvent s π t δ) ≤ ENNReal.ofReal δ :=
  PACBayes.catoni_pacBayes s hS hloss hmeas hπ hπ1 t hδ

/-! ## 4. Merged Countable-Class Binomial Occam Theory (`OccamBinomial`) -/

/-- The binomial Occam bad event on `BatchSetup`: some parameter `θ` has its observed error count
in the lower `δ · w θ` tail of `Binomial(n, realRisk s θ)`. -/
def occamEvent (s : BatchSetup X Y O Θ U n) (w : Θ → ℝ≥0∞) (δ : ℝ) : Set (Fin n → X × Y) :=
  {d | ∃ θ, binomCdf n (numErrors (pointLossReal s) d θ) (realRisk s θ) ≤ δ * (w θ).toReal}

/-- Single fixed-hypothesis Clopper–Pearson bound grounded on `BatchSetup`. -/
theorem clopperPearson_setup [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.ZeroOne s.loss)
    {θ : Θ} (hmeas : Measurable (pointLossReal s θ)) (δ : ℝ) :
    s.sampling {d | binomCdf n (numErrors (pointLossReal s) d θ) (realRisk s θ) ≤ δ} ≤
      ENNReal.ofReal δ := by
  rw [hS]
  exact BinomialTail.clopperPearson (pointLossReal_zero_or_one s hloss θ) hmeas δ

/-- **Countable-class binomial Occam bound**: on IID data with the `0-1` loss, a countable
architecture, and prior Kraft weights `w` with `∑' θ, w θ ≤ 1`, the event that some parameter has
its error count in its lower `δ · w θ` binomial tail has probability at most `δ`. -/
theorem occam_binomial [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {w : Θ → ℝ≥0∞} (hw : ∑' θ, w θ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    s.sampling (occamEvent s w δ) ≤ ENNReal.ofReal δ := by
  have : Countable Θ := hcount
  have hfin : ∀ θ, w θ ≠ ∞ := fun θ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum θ).trans hw)
  have hU : occamEvent s w δ =
      ⋃ θ, {d : Fin n → X × Y |
        binomCdf n (numErrors (pointLossReal s) d θ) (realRisk s θ) ≤ δ * (w θ).toReal} := by
    ext d
    simp [occamEvent]
  rw [hS]
  calc sampleLaw (dataLaw s) n (occamEvent s w δ)
      ≤ ∑' θ, sampleLaw (dataLaw s) n
          {d : Fin n → X × Y |
            binomCdf n (numErrors (pointLossReal s) d θ) (realRisk s θ) ≤ δ * (w θ).toReal} :=
        hU ▸ measure_iUnion_le _
    _ ≤ ∑' θ, ENNReal.ofReal δ * w θ := ENNReal.tsum_le_tsum fun θ =>
        (BinomialTail.clopperPearson (pointLossReal_zero_or_one s hloss θ) (hmeas θ) _).trans
          (by rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_toReal (hfin θ)])
    _ = ENNReal.ofReal δ * ∑' θ, w θ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal δ := by
        simpa using mul_le_mul_right hw (ENNReal.ofReal δ)

/-- Reading the binomial Occam bound off a realized sample: if `θ` makes at most `k` errors on `d`,
`binomCdf n k p ≤ δ · (w θ).toReal`, and `p < realRisk s θ`, then `d ∈ occamEvent s w δ`. -/
theorem mem_occamEvent [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure (dataLaw s)] (hloss : Objective.ZeroOne s.loss)
    {w : Θ → ℝ≥0∞} {θ : Θ} (hmeas : Measurable (pointLossReal s θ))
    {d : Fin n → X × Y} {k : ℕ} {p δ : ℝ}
    (hk : numErrors (pointLossReal s) d θ ≤ k) (hp : 0 ≤ p)
    (hcdf : binomCdf n k p ≤ δ * (w θ).toReal) (hpR : p < realRisk s θ) :
    d ∈ occamEvent s w δ :=
  ⟨θ, BinomialTail.mem_clopperPearson_event (pointLossReal_zero_or_one s hloss θ)
    hmeas hk hp hcdf hpR⟩

/-- Finite-class uniform-weight specialization of `occam_binomial`, reusing
`Foundations.Probability.uniformWeight` and `tsum_uniformWeight`. -/
theorem occam_binomial_finite_uniform [DecidableEq Y] [Fintype Θ] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    s.sampling (occamEvent s (uniformWeight (Set.univ : Set Θ)) δ) ≤ ENNReal.ofReal δ :=
  occam_binomial s hS hloss (@Finite.to_countable Θ (Finite.of_fintype Θ)) hmeas
    (tsum_uniformWeight (Set.univ : Set Θ)) hδ

/-! ## 5. First-Class `TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

section TheoremFamiliesAndDominance

/-- Region of IID batch setups with a probability data law. -/
def iidProbRegion : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧ Sampling.IID (dataLaw s) s.sampling}

/-- Region of IID finite-class bounded-`[0, 1]` setups with measurable pointwise losses. -/
def finiteBoundedIIDRegion : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.Bounded01 s.loss ∧
       Architecture.FiniteClass s.model ∧
       (∀ θ, Measurable (pointLossReal s θ))}

/-- Region of IID countable-class `0-1` setups with measurable pointwise losses. -/
def countableZeroOneIIDRegion [DecidableEq Y] : BatchRegion X Y Y Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.ZeroOne s.loss ∧
       Architecture.CountableClass s.model ∧
       (∀ θ, Measurable (pointLossReal s θ))}

/-- Region of IID finite-class `0-1` setups with measurable pointwise losses. -/
def finiteZeroOneIIDRegion [DecidableEq Y] : BatchRegion X Y Y Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.ZeroOne s.loss ∧
       Architecture.FiniteClass s.model ∧
       (∀ θ, Measurable (pointLossReal s θ))}

/-- Exact held-out binomial count law `TheoremFamily` (modality `.exact`). -/
def samplingCountExactFamily {E : Set (X × Y)} (hE : MeasurableSet E) (k : ℕ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := iidProbRegion
  conclusion := fun s =>
    s.sampling {d | count E d ≤ k} = ENNReal.ofReal (binomCdf n k ((dataLaw s).real E))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun s ⟨hprob, hS⟩ =>
    @sampling_count_le X Y O Θ U _ _ _ n s hprob hS E hE k

/-- Finite-class Hoeffding uniform deviation `TheoremFamily` (`Problems.ProbBound`). -/
def uniformDeviationProbBoundFamily (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finiteBoundedIIDRegion
  conclusion := fun s =>
    ProbBound s.sampling (supAbsDev s) (ENNReal.ofReal ε)
      (ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s ⟨hprob, hS, hloss, hfin, hmeas⟩ =>
    @uniformDeviation_probBound X Y O Θ U _ _ _ n s hprob hS hloss hfin hmeas hn ε hε

/-- Finite-class Hoeffding expected uniform deviation `TheoremFamily` (`Problems.ExpBound`). -/
def uniformDeviationExpBoundFamily (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finiteBoundedIIDRegion
  conclusion := fun s =>
    ExpBound s.sampling (supAbsDev s)
      (ENNReal.ofReal ε + ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun s ⟨hprob, hS, hloss, hfin, hmeas⟩ =>
    @uniformDeviation_expBound X Y O Θ U _ _ _ n s hprob hS hloss hfin hmeas hn ε hε

/-- **Kernel-checked quantifier dominance `ℙ ⪰ 𝔼`**: the high-probability finite-class uniform
deviation bound directly dominates its expectation bound via
`Problems.probBound_implies_expBound_of_bounded`. -/
theorem uniformDeviationProbBound_dominates_expBound (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Dominates
      (uniformDeviationProbBoundFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn hε).toClaimSpec
      (uniformDeviationExpBoundFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn hε).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s ⟨hprob, hS, hloss, hfin, hmeas⟩ hpb => ?_⟩
  have : IsProbabilityMeasure (dataLaw s) := hprob
  have : Finite Θ := hfin
  have : Countable Θ := Finite.to_countable
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  have hmeas_set : MeasurableSet {d | ENNReal.ofReal ε < supAbsDev s d} := by
    have heq : {d | ENNReal.ofReal ε < supAbsDev s d} =
        ⋃ θ : Θ, {d | ε < |realEmpRisk s d θ - realRisk s θ|} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, supAbsDev, lt_iSup_iff]
      refine exists_congr fun θ => ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le
    rw [heq]
    refine MeasurableSet.iUnion fun θ => ?_
    have hemp_meas : Measurable (fun d : Fin n → X × Y => realEmpRisk s d θ) := by
      unfold realEmpRisk StatLean.StatisticalLearning.empRisk
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        (hmeas θ).comp (measurable_pi_apply i))
    exact measurableSet_lt measurable_const (hemp_meas.sub measurable_const).abs
  have hexp := probBound_implies_expBound_of_bounded s.sampling hmeas_set
    (supAbsDev_le_one s hloss hmeas) hpb
  change ExpBound s.sampling (supAbsDev s)
    (ENNReal.ofReal ε + ENNReal.ofReal (2 * Nat.card Θ * Real.exp (-2 * n * ε ^ 2)))
  simpa only [one_mul] using hexp

/-- Countable-class Kraft-weighted binomial Occam `TheoremFamily`. -/
def occamBinomialFamily [DecidableEq Y] :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := countableZeroOneIIDRegion
  conclusion := fun s =>
    ∀ (w : Θ → ℝ≥0∞), ∑' θ, w θ ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      s.sampling (occamEvent s w δ) ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s ⟨hprob, hS, hloss, hcount, hmeas⟩ _ hw _ hδ =>
    @occam_binomial X Y Θ U _ _ _ n _ s hprob hS hloss hcount hmeas _ hw _ hδ

/-- Finite-class uniform-weight binomial Occam `TheoremFamily`. -/
def occamBinomialFiniteUniformFamily [DecidableEq Y] [Fintype Θ] :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := finiteZeroOneIIDRegion
  conclusion := fun s =>
    ∀ δ : ℝ, 0 ≤ δ →
      s.sampling (occamEvent s (uniformWeight (Set.univ : Set Θ)) δ) ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s ⟨hprob, hS, hloss, _, hmeas⟩ _ hδ =>
    @occam_binomial_finite_uniform X Y Θ U _ _ _ n _ _ s hprob hS hloss hmeas _ hδ

/-- **Kernel-checked dominance**: countable Kraft-weighted binomial Occam dominates finite-class
uniform-weight binomial Occam (both strictly weaker region `FiniteClass ⊆ CountableClass` and
stronger conclusion `∀ w` vs uniform weight). -/
theorem occamBinomial_dominates_finiteUniform [DecidableEq Y] [Fintype Θ] :
    Dominates
      (occamBinomialFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n)).toClaimSpec
      (occamBinomialFiniteUniformFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n)).toClaimSpec := by
  refine ⟨fun s ⟨hprob, hS, hloss, hfin, hmeas⟩ =>
      ⟨hprob, hS, hloss, hfin.countableClass, hmeas⟩,
    fun s _ hoccam δ hδ => hoccam (uniformWeight (Set.univ : Set Θ))
      (tsum_uniformWeight (Set.univ : Set Θ)) δ hδ⟩

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Generalization.Statistics
