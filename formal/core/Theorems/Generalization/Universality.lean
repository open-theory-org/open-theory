import Objects.Setup
import Objects.Derived
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Witnesses
import Foundations.Probability.BinomialTail
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.Statistics

/-! # Universality of the Held-Out Error Law

Layer 5 (`Theorems.Generalization.Universality`) grounds universality of the IID held-out error
distribution directly onto `Objects.Setup.BatchSetup`, `Assumptions.Lattice.BatchRegion`, and
`Problems.Guarantees.{ExactLimit, Universal}`:

1. **Exact binomial law of `numErrors`** (`sampling_numErrors_le`, `heldout_errors_exact`):
   on IID data with the `0-1` loss, the cumulative distribution function of the number of errors
   of a fixed parameter `θ` is `Binomial(n, realRisk s θ)`, independent of population, task,
   architecture, and algorithm;
2. **Exact `ε = 0` cross-setting universality** (`heldout_errors_universal`):
   retarged directly to `Problems.Universal` on `heldoutRiskFiber θ r : BatchRegion`;
3. **Well-posed non-vacuity witness** (`heldoutRiskFiber_wellPosedWitnessed`) via
   `Assumptions.Witnesses.stdUniformIIDSetup`;
4. **First-class `Problems.TheoremFamily` exports & kernel-checked `Problems.Dominates` edges**
   linking exact binomial law, zero-variation universality, `ε`-relaxed universality, and the
   well-posed sub-fiber.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.BinomialTail
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.Statistics
open scoped ENNReal

namespace OpenTheory.Theorems.Generalization.Universality

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-! ## 1. Exact Held-Out Error Law & Universality Region -/

/-- The `ℝ≥0∞`-valued held-out error-count CDF `ℙ(numErrors ≤ k)` for a fixed parameter `θ`. -/
def heldoutErrorCdf (θ : Θ) (k : ℕ) (s : BatchSetup X Y Y Θ U n) : ℝ≥0∞ :=
  s.sampling {d | numErrors (pointLossReal s) d θ ≤ k}

/-- Real-valued held-out error-count CDF `(ℙ(numErrors ≤ k)).toReal`. -/
def heldoutErrorCdfReal (θ : Θ) (k : ℕ) (s : BatchSetup X Y Y Θ U n) : ℝ :=
  (heldoutErrorCdf θ k s).toReal

/-- On IID data with the `0-1` loss, the number of errors of a fixed parameter `θ` on the dataset
follows `Binomial(n, realRisk s θ)`. -/
theorem sampling_numErrors_le [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure (dataLaw s)] (hS : Sampling.IID (dataLaw s) s.sampling)
    (hloss : Objective.ZeroOne s.loss) {θ : Θ} (hθ : Measurable (pointLossReal s θ)) (k : ℕ) :
    heldoutErrorCdf θ k s = ENNReal.ofReal (binomCdf n k (realRisk s θ)) := by
  have h01 := pointLossReal_zero_or_one s hloss θ
  unfold heldoutErrorCdf
  rw [realRisk, risk_eq_measureReal h01 hθ]
  exact sampling_count_le s hS (measurableSet_errors hθ) k

/-- The fiber of IID `0-1`-loss batch setups where fixed parameter `θ` has measurable pointwise
loss and population risk equal to `r`. -/
def heldoutRiskFiber [DecidableEq Y] (θ : Θ) (r : ℝ) : BatchRegion X Y Y Θ U n :=
  {s | Sampling.IID (dataLaw s) s.sampling ∧
       Population.Probability s.world.population ∧
       IsMarkovKernel s.world.task ∧
       Objective.ZeroOne s.loss ∧
       Measurable (pointLossReal s θ) ∧
       realRisk s θ = r}

/-- **Exact held-out error-count law on `heldoutRiskFiber θ r`** (`Problems.ExactLimit`). -/
theorem heldout_errors_exact [DecidableEq Y] (θ : Θ) (r : ℝ) (k : ℕ) :
    ExactLimit (heldoutRiskFiber (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r)
      (heldoutErrorCdf θ k) (fun _ => ENNReal.ofReal (binomCdf n k r)) := by
  rintro s ⟨hS, hP, hκ, hloss, hθ, hr⟩
  have : IsProbabilityMeasure s.world.population := hP
  have : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw World.dataLaw
    infer_instance
  rw [sampling_numErrors_le s hS hloss hθ k, hr]

/-- **Held-out error law universality (`Problems.Universal` with `ε = 0`)**:
over all IID `0-1`-loss batch setups in which parameter `θ` has risk `r`, the probability of at
most `k` errors of `θ` on the dataset is completely invariant across populations, tasks,
architectures, and algorithms. -/
theorem heldout_errors_universal [DecidableEq Y] (θ : Θ) (r : ℝ) (k : ℕ) :
    Problems.Universal (heldoutRiskFiber (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r)
      (heldoutErrorCdfReal θ k) 0 := by
  intro s hs s' hs'
  have h1 := heldout_errors_exact (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r k s hs
  have h2 := heldout_errors_exact (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r k s' hs'
  simp only [heldoutErrorCdfReal, h1, h2, sub_self, abs_zero, le_refl]

/-- Well-posed non-vacuity witness for `heldoutRiskFiber` at `θ = true`, `r = 0`, reusing
Layer 3 `Assumptions.Witnesses.stdUniformIIDSetup`. -/
theorem heldoutRiskFiber_wellPosedWitnessed (n : ℕ) :
    WellPosedWitnessed
      (heldoutRiskFiber (X := Bool) (Y := Bool) (Θ := Bool) (U := Bool) (n := n) true 0) := by
  refine ⟨stdUniformIIDSetup n, ?_, stdUniformIIDSetup_wellPosed n⟩
  have hwp := stdUniformIIDSetup_wellPosed n
  have hprob : IsProbabilityMeasure (dataLaw (stdUniformIIDSetup n)) :=
    hwp.isProbabilityMeasure_dataLaw
  have hr0 : realRisk (stdUniformIIDSetup n) true = 0 := by
    have henn0 : ennRisk (stdUniformIIDSetup n) true = 0 := by
      have hzr := stdUniformIIDSetup_zeroLossRealizable n
      unfold ennRisk pointLossENN pointLoss dataLaw World.dataLaw
      dsimp only [stdUniformIIDSetup]
      rw [Measure.lintegral_compProd (measurable_of_countable _)]
      trans (∫⁻ _ : Bool, (0 : ℝ≥0∞) ∂(uniformOn (Set.univ : Set Bool)))
      · congr 1
        funext a
        rw [Kernel.deterministic_apply measurable_id a,
          lintegral_dirac' _ (measurable_of_countable _)]
        simp [stdBoolModel, stdBoolZeroOneLoss]
      · simp
    have hnn : ∀ z, 0 ≤ pointLoss (stdUniformIIDSetup n) true z :=
      PACBayes.pointLoss_nonneg_of_bounded01 (stdUniformIIDSetup n)
        (stdUniformIIDSetup_bounded01 n) true
    have hfin : ∀ z, pointLoss (stdUniformIIDSetup n) true z ≠ ⊤ :=
      PACBayes.pointLoss_ne_top_of_bounded01 (stdUniformIIDSetup n)
        (stdUniformIIDSetup_bounded01 n) true
    have hint : Integrable (pointLossReal (stdUniformIIDSetup n) true)
        (dataLaw (stdUniformIIDSetup n)) :=
      PACBayes.loss_integrable
        (PACBayes.pointLossReal_mem_Icc (stdUniformIIDSetup n) (stdUniformIIDSetup_bounded01 n))
        (fun _ => measurable_of_countable _) true
    have heq := ennRisk_eq_ofReal_realRisk (stdUniformIIDSetup n) true hnn hfin hint
    rw [henn0] at heq
    have hge : 0 ≤ realRisk (stdUniformIIDSetup n) true :=
      (PACBayes.risk_mem (D := dataLaw (stdUniformIIDSetup n))
        (PACBayes.pointLossReal_mem_Icc (stdUniformIIDSetup n) (stdUniformIIDSetup_bounded01 n))
        (fun _ => measurable_of_countable _) true).1
    have hle : realRisk (stdUniformIIDSetup n) true ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp heq.symm
    exact le_antisymm hle hge
  refine ⟨stdUniformIIDSetup_iid n, hwp.prob_population, hwp.markov_task,
    stdUniformIIDSetup_zeroOne n, measurable_of_countable _, hr0⟩

/-! ## 2. First-Class `TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

section TheoremFamiliesAndDominance

/-- Exact held-out binomial error-count `TheoremFamily` on `heldoutRiskFiber θ r`. -/
def heldoutErrorsExactFamily [DecidableEq Y] (θ : Θ) (r : ℝ) (k : ℕ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := heldoutRiskFiber θ r
  conclusion := fun s => heldoutErrorCdf θ k s = ENNReal.ofReal (binomCdf n k r)
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := heldout_errors_exact θ r k

/-- Well-posed sub-fiber of `heldoutRiskFiber θ r`. -/
def wellPosedHeldoutRiskFiber [DecidableEq Y] [MeasurableSpace Θ] (θ : Θ) (r : ℝ) :
    BatchRegion X Y Y Θ U n :=
  heldoutRiskFiber θ r ∩ {s | s.WellPosed}

/-- Well-posed sub-fiber specialization of `heldoutErrorsExactFamily`. -/
def wellPosedHeldoutErrorsExactFamily [DecidableEq Y] [MeasurableSpace Θ] (θ : Θ) (r : ℝ) (k : ℕ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := wellPosedHeldoutRiskFiber θ r
  conclusion := fun s => heldoutErrorCdf θ k s = ENNReal.ofReal (binomCdf n k r)
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := (heldout_errors_exact θ r k).mono Set.inter_subset_left

/-- Pairwise `ε`-universality `TheoremFamily` on `heldoutRiskFiber θ r ×ˢ heldoutRiskFiber θ r`. -/
def heldoutErrorsPairFamily [DecidableEq Y] (θ : Θ) (r : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    TheoremFamily (BatchSetup X Y Y Θ U n × BatchSetup X Y Y Θ U n) where
  region := heldoutRiskFiber θ r ×ˢ heldoutRiskFiber θ r
  conclusion := fun p => |heldoutErrorCdfReal θ k p.1 - heldoutErrorCdfReal θ k p.2| ≤ ε
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .sensitivityShift
      quantifier := .deterministic
      modality := .universal }
  proved := fun p hp =>
    ((heldout_errors_universal θ r k).mono_eps hε) p.1 hp.1 p.2 hp.2

/-- Exact `ε = 0` pairwise universality `TheoremFamily`. -/
def heldoutErrorsZeroVariationFamily [DecidableEq Y] (θ : Θ) (r : ℝ) (k : ℕ) :
    TheoremFamily (BatchSetup X Y Y Θ U n × BatchSetup X Y Y Θ U n) :=
  heldoutErrorsPairFamily θ r k 0 le_rfl

/-- **Kernel-checked dominance**: `heldoutErrorsExactFamily` dominates its well-posed sub-fiber
specialization. -/
theorem heldoutErrorsExact_dominates_wellPosed [DecidableEq Y] [MeasurableSpace Θ]
    (θ : Θ) (r : ℝ) (k : ℕ) :
    Dominates
      (heldoutErrorsExactFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r k).toClaimSpec
      (wellPosedHeldoutErrorsExactFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r k).toClaimSpec :=
  ⟨Set.inter_subset_left, fun _ _ h => h⟩

/-- **Kernel-checked dominance**: exact `ε = 0` universality dominates `ε`-tolerance universality
for every `0 ≤ ε`. -/
theorem heldoutErrorsZeroVariation_dominates_eps [DecidableEq Y]
    (θ : Θ) (r : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Dominates
      (heldoutErrorsZeroVariationFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r k).toClaimSpec
      (heldoutErrorsPairFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (n := n) θ r k ε hε).toClaimSpec :=
  ⟨Set.Subset.rfl, fun _ _ h0 => h0.trans hε⟩

/-- **Exact-to-universal structural bridge**: any exact held-out binomial law on a region `R`
immediately entails `Problems.Universal R (heldoutErrorCdfReal θ k) 0`. -/
theorem exactLimit_implies_universal {R : BatchRegion X Y Y Θ U n} {θ : Θ} {k : ℕ} {c : ℝ≥0∞}
    (h : ExactLimit R (heldoutErrorCdf θ k) (fun _ => c)) :
    Problems.Universal R (heldoutErrorCdfReal θ k) 0 := by
  intro s hs s' hs'
  simp only [heldoutErrorCdfReal, h s hs, h s' hs', sub_self, abs_zero, le_refl]

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Generalization.Universality
