import Theory.Pillars
import Assumptions.Near
import Assumptions.Objective
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Risks on a noiseless task

The identities that every region theorem with a noiseless task (`Task.Deterministic`) uses:

| Lemma | Says |
| --- | --- |
| `Task.Deterministic.measurable`, `.isMarkovKernel` | a noiseless task has a measurable target and is a Markov kernel |
| `Setting.risk_eq_integral` | `s.risk θ = ∫ loss (f_θ x) (f x) dP` (Mathlib `Measure.compProd_deterministic`) |
| `Setting.risk_eq_taskDist` | under the `0-1` loss, `s.risk θ = taskDist P f_θ f` |
| `Setting.bayesRisk_le_zero` | under the `0-1` loss the Bayes risk is `0` or less (the target is a predictor) |
| `Setting.risk_le_excessRisk` | hence the excess risk is at least the risk |

They were first proved for the bridge (`Bridge.Transfer`, `Bridge.Chain`), which now uses these. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Assumptions

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- A noiseless task kernel has a measurable target: `f ⁻¹' A = {x | κ x A = 1}`. -/
theorem Task.Deterministic.measurable {κ : Kernel X Y} {f : X → Y}
    (h : Task.Deterministic κ f) : Measurable f := by
  intro A hA
  have : f ⁻¹' A = (fun x => κ x A) ⁻¹' {1} := by
    ext x
    simp only [Set.mem_preimage, h x, Measure.dirac_apply' _ hA, Set.mem_singleton_iff]
    by_cases hx : f x ∈ A <;> simp [hx]
  rw [this]
  exact Kernel.measurable_coe κ hA (measurableSet_singleton 1)

/-- A noiseless task kernel is a Markov kernel. -/
theorem Task.Deterministic.isMarkovKernel {κ : Kernel X Y} {f : X → Y}
    (h : Task.Deterministic κ f) : IsMarkovKernel κ :=
  ⟨fun x => by rw [h x]; infer_instance⟩

/-- A noiseless task is the deterministic kernel of its target. -/
theorem Task.Deterministic.eq_deterministic {κ : Kernel X Y} {f : X → Y}
    (h : Task.Deterministic κ f) : κ = Kernel.deterministic f h.measurable :=
  Kernel.ext fun x => (h x).trans (Kernel.deterministic_apply h.measurable x).symm

namespace Setting

/-- The law of one example under a noiseless task is the pushforward of the population by
`x ↦ (x, f x)`. -/
theorem law_eq_map (s : Setting X Y O Θ U n) [SFinite s.population] {f : X → Y}
    (hκ : Task.Deterministic s.task f) :
    s.law = s.population.map fun x => (x, f x) := by
  rw [Setting.law, dataLaw, hκ.eq_deterministic, Measure.compProd_deterministic]

/-- The risk of a setting with noiseless task `f` is the loss of `θ` against `f x`, averaged
over the population. -/
theorem risk_eq_integral (s : Setting X Y O Θ U n) [SFinite s.population] {f : X → Y}
    (hκ : Task.Deterministic s.task f) {θ : Θ} (hℓ : Measurable (s.pointLoss θ)) :
    s.risk θ = ∫ x, s.loss (s.model θ x) (f x) ∂s.population := by
  rw [Setting.risk, StatLean.StatisticalLearning.risk, s.law_eq_map hκ]
  have hφ : Measurable fun x => (x, f x) := measurable_id.prodMk hκ.measurable
  rw [integral_map hφ.aemeasurable hℓ.aestronglyMeasurable]
  rfl

/-- **Risk under the `0-1` loss** with a noiseless task: the disagreement rate of the model and
the target, `s.risk θ = taskDist P (f_θ) f`. -/
theorem risk_eq_taskDist [DecidableEq Y] (s : Setting X Y Y Θ U n)
    [IsFiniteMeasure s.population] {f : X → Y} (hf : Task.Deterministic s.task f)
    (hloss : Objective.ZeroOne s.loss) {θ : Θ} (hθ : Measurable (s.pointLoss θ)) :
    s.risk θ = (taskDist s.population (s.model θ) f).toReal := by
  unfold Objective.ZeroOne at hloss
  rw [s.risk_eq_integral hf hθ]
  have hmf : Measurable fun x => s.pointLoss θ (x, f x) :=
    hθ.comp (measurable_id.prodMk hf.measurable)
  have hset : MeasurableSet {x | s.model θ x ≠ f x} := by
    convert hmf (measurableSet_singleton (1 : ℝ)) using 1
    ext x
    by_cases h : s.model θ x = f x <;> simp [Setting.pointLoss, hloss, h]
  have hind : (fun x => s.loss (s.model θ x) (f x)) = {x | s.model θ x ≠ f x}.indicator 1 := by
    funext x
    by_cases h : s.model θ x = f x <;> simp [hloss, h]
  rw [hind, integral_indicator_one hset]
  rfl

/-- The `0-1` loss takes values in `[0, 1]`. -/
theorem pointLoss_mem_Icc [DecidableEq Y] (s : Setting X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) (z : X × Y) :
    s.pointLoss θ z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Objective.ZeroOne at hloss
  simp only [Setting.pointLoss, hloss]
  split_ifs <;> norm_num

/-- Under the `0-1` loss and a noiseless task, the Bayes risk is at most `0`: the target itself
is a measurable predictor with no error. (It is exactly `0`; the upper bound is what excess-risk
lower bounds use.) -/
theorem bayesRisk_le_zero [DecidableEq Y] (s : Setting X Y Y Θ U n)
    [SFinite s.population] {f : X → Y} (hf : Task.Deterministic s.task f)
    (hloss : Objective.ZeroOne s.loss) : s.bayesRisk ≤ 0 := by
  unfold Objective.ZeroOne at hloss
  -- the target's risk is `0`: by `integral_map` if the integrand is measurable for the law,
  -- and by Mathlib's convention for non-integrable functions otherwise
  have hzero : StatLean.StatisticalLearning.risk s.law (fun g z => s.loss (g z.1) z.2) f = 0 := by
    show ∫ z, s.loss (f z.1) z.2 ∂s.law = 0
    by_cases hm : AEStronglyMeasurable (fun z : X × Y => s.loss (f z.1) z.2) s.law
    · have hφ : Measurable fun x => (x, f x) := measurable_id.prodMk hf.measurable
      rw [s.law_eq_map hf] at hm ⊢
      rw [integral_map hφ.aemeasurable hm]
      simp [hloss]
    · exact integral_undef fun h => hm h.aestronglyMeasurable
  unfold bayesRisk StatLean.StatisticalLearning.bestRisk
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf.measurable, hzero⟩
  rintro _ ⟨g, -, rfl⟩
  refine integral_nonneg fun z => ?_
  simp only [hloss]
  split_ifs <;> norm_num

/-- Under the `0-1` loss and a noiseless task, the excess risk is at least the risk. -/
theorem risk_le_excessRisk [DecidableEq Y] (s : Setting X Y Y Θ U n)
    [SFinite s.population] {f : X → Y} (hf : Task.Deterministic s.task f)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) : s.risk θ ≤ s.excessRisk θ := by
  unfold excessRisk
  linarith [s.bayesRisk_le_zero hf hloss]

end Setting

end OpenTheory.Assumptions
