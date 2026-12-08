import Foundations.Probability.McDiarmid
import Foundations.Probability.BinomialTail
import Foundations.LinearAlgebra.Frobenius
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.Joint
import Assumptions.World.Sampling
import Assumptions.World.Task
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Problems.BridgeContract
import Theorems.Bridge.Basic
import Theorems.Bridge.Tester
import Theorems.Bridge.Transfer
import Theorems.Bridge.Sampling
import Theorems.Bridge.Impossibility
import Theorems.Bridge.TrainedTransfer
import Theorems.Generalization.StabilityTransfer
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # End-to-End Coupled Empirical Bridge Certificates & Quantitative Tightness

Layer 5 (`Theorems.Bridge.EmpiricalCert`) upgrades legacy `Bridge/Generative/EmpiricalBridgeCert.lean`
and `Bridge/Demo/RealWorld.lean` directly onto the Layer 1–4 spine (`Foundations.Probability.McDiarmid`,
`Foundations.Probability.BinomialTail`, `Foundations.LinearAlgebra.Frobenius`, `Objects.{Setup,
Derived,Metrics}`, `Assumptions.{Lattice,Joint,World.Sampling,World.Task}`, and
`Problems.{Taxonomy,Guarantees,Dominance,BridgeContract}`):

1. **Finite-Space Stability Concentration (Zero McDiarmid Duplication):**
   directly calls `Foundations.Probability.McDiarmid.finite_mcdiarmid_upper_tail` to prove
   `uniformReplaceOneStable_risk_concentration` and `ridge_stability_risk_concentration`
   (`exp (-2 * n * wd² * η² / C²)`).
2. **Explicit `Problems.ResidualAssumptions` & `Problems.CoupledEmpiricalBridgeContract` on
   `(sampleLaw Q m_loc).prod s_emp.sampling`:**
   - `empiricalBridgeResidual` inhabits `Problems.ResidualAssumptions (BatchSetup X Y O Θ U n)`
     explicitly surfacing A1 (IID query access, IID training access), A4 (label fidelity), and
     probability population normalization;
   - `empirical_bridge_expected_risk_guarantee` and `empiricalBridgeCoupledContract` hold on
     **general measurable spaces `(X, Y)`** (zero `[Fintype]` restriction) via
     `Theorems.Bridge.TrainedTransfer.trained_learner_nearDetTask_transfer`;
   - `empirical_bridge_coupled_union_bound` and `empirical_bridge_end_to_end_guarantee` follow
     directly from `Problems.CoupledEmpiricalBridgeContract.joint_failure_le`.
3. **Quantitative Tightness & Non-Vacuity Diagnostics (`n`-Independent vs. Naive Dataset-TV):**
   `nonvacuous_regime_iff`, `naive_tv_vacuous_of_sample_size`,
   `ridge_vs_naive_tv_strict_separation`, and `ridge_vs_naive_tv_ratio_tendsto_atTop`.
4. **General-Space First-Principles Empirical Ridge Expected-Risk Upper Bound:**
   `empRidgeMinimizerXY_expected_risk_le_half_add_stability` (general measurable `X`, plus finite
   specialization) via `StabilityTransfer.uniformStability_expected_genGap_le_bounded` and
   `SpectralGDAndEmpiricalRidge.empRidgeLoss_exact_quadratic_identity`.
5. **Structure-Free Held-Out Certificates (Folded from `Bridge/Demo/RealWorld.lean`):**
   `heldout_certificate` and `heldout_clopperPearson` on `Objects.BatchSetup`.
6. **Task-Agnostic `EmpiricalDatasetLocalizationCert` & Coupled Held-Out + Two-Sample IPM Contract:**
   - `heldoutIPMCoupledContract` inhabits `Problems.CoupledEmpiricalBridgeContract` on
     `(sampleLaw refLaw n_held).prod (twoSampleLaw refLaw deployLaw m_ipm)` for all `m_ipm : ℕ`;
   - `coupled_heldout_binomial_and_ipm_transfer` follows directly from `joint_failure_le`;
   - `empirical_dataset_iid_vs_mixture_untestable` surfaces the untestable IID-vs-mixture barrier
     via `Theorems.Bridge.Impossibility.mixtureOfIID_undetectable'`;
   - `coupled_heldout_ipm_numerical_witness` supplies a clean task-agnostic concrete numerical
     non-vacuity witness grounded directly on `heldoutIPMCoupledContract`.
7. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges:**
   `heldoutClopperPearsonFamily`, `heldoutCertificateFamily`,
   `heldoutClopperPearson_dominates_fixedThreshold`, `empiricalBridgeEndToEndFamily`,
   `empiricalBridgeEndToEnd_dominates_naiveTV`, and `coupledHeldoutIPMFamily`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open OpenTheory.Foundations.Probability.McDiarmid
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.BinomialTail
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Joint OpenTheory.Assumptions.World
open OpenTheory.Problems
open OpenTheory.Theorems.Bridge
open OpenTheory.Theorems.Bridge.Sampling
open OpenTheory.Theorems.Bridge.Impossibility
open OpenTheory.Theorems.Bridge.TrainedTransfer
open OpenTheory.Theorems.Generalization.StabilityTransfer
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open StatLean.StatisticalLearning
open scoped Classical ENNReal NNReal BigOperators

namespace OpenTheory.Theorems.Bridge.EmpiricalCert

/-! ## Section 1: Finite-Space Stability Concentration (Reusing `Foundations.Probability.McDiarmid`) -/

section StabilityConcentration

private lemma integrable_of_fintype_emp {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x : α, |f x|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

private lemma integral_eq_sum_toReal_emp {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    ∫ x, f x ∂μ = ∑ x : α, (μ {x}).toReal * f x := by
  rw [integral_fintype (integrable_of_fintype_emp μ f)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, smul_eq_mul]

private lemma sum_singleton_toReal_eq_one_emp {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, (μ {x}).toReal = 1 := by
  have h1 : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
  rw [integral_eq_sum_toReal_emp] at h1
  simpa using h1

/-- **Population-Risk Concentration for Uniformly Stable Learners:** if `A` satisfies
`UniformReplaceOneStable A loss β` (`β > 0`), then the realized population risk
`S ↦ risk ρ loss (A S)` satisfies bounded differences `≤ β` and concentrates above its expectation
via `Foundations.Probability.McDiarmid.finite_mcdiarmid_upper_tail` with tail
`exp (-2 * η² / (n * β²))`. -/
theorem uniformReplaceOneStable_risk_concentration
    {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (hstab : UniformReplaceOneStable A loss β) :
    sampleLaw ρ n {S | (∫ S', risk ρ loss (A S') ∂(sampleLaw ρ n)) + η ≤ risk ρ loss (A S)} ≤
      ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
  refine finite_mcdiarmid_upper_tail ρ hn (fun S => risk ρ loss (A S)) hβ hη ?_
  intro S i z'
  unfold risk
  rw [integral_eq_sum_toReal_emp, integral_eq_sum_toReal_emp, ← Finset.sum_sub_distrib]
  have hre :
      ∑ z : Z, ((ρ {z}).toReal * loss (A S) z -
          (ρ {z}).toReal * loss (A (Function.update S i z')) z) =
        ∑ z : Z, (ρ {z}).toReal * (loss (A S) z - loss (A (Function.update S i z')) z) :=
    Finset.sum_congr rfl fun z _ => by ring
  rw [hre]
  calc |∑ z : Z, (ρ {z}).toReal * (loss (A S) z - loss (A (Function.update S i z')) z)|
      ≤ ∑ z : Z, |(ρ {z}).toReal * (loss (A S) z - loss (A (Function.update S i z')) z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Z, (ρ {z}).toReal * β := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hstab S i z' z) ENNReal.toReal_nonneg
    _ = β := by
        rw [← Finset.sum_mul, sum_singleton_toReal_eq_one_emp ρ, one_mul]

/-- **Ridge-Stability Exponential Concentration (`β = C / (n * wd)`):** when replace-one stability
scales as `C / (n * wd)` (`0 < C`, `0 < wd`, `1 ≤ n`), the realized population risk exceeds its
expectation by `η ≥ 0` with probability at most `exp (-2 * n * wd² * η² / C²)` — decaying
exponentially in sample size `n`. -/
theorem ridge_stability_risk_concentration
    {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {C wd η : ℝ}
    (hC : 0 < C) (hwd : 0 < wd) (hη : 0 ≤ η)
    (hstab : UniformReplaceOneStable A loss (C / ((n : ℝ) * wd))) :
    sampleLaw ρ n {S | (∫ S', risk ρ loss (A S') ∂(sampleLaw ρ n)) + η ≤ risk ρ loss (A S)} ≤
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < C / ((n : ℝ) * wd) := div_pos hC (mul_pos hn_pos hwd)
  have hconc := uniformReplaceOneStable_risk_concentration ρ hn A loss hβ_pos hη hstab
  have hexp :
      -2 * η ^ 2 / ((n : ℝ) * (C / ((n : ℝ) * wd)) ^ 2) =
        -2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hwd_ne : wd ≠ 0 := ne_of_gt hwd
    field_simp [hn_ne, hC_ne, hwd_ne]
  rwa [hexp] at hconc

end StabilityConcentration

/-! ## Section 2: `Problems.ResidualAssumptions` & `Problems.CoupledEmpiricalBridgeContract` on `μ_loc × μ_train` -/

section CoupledEndToEndBridge

/-- **Explicit `Problems.ResidualAssumptions` for an Empirical Bridge Setup:**
surfaces the untestable sampling/fidelity assumptions carried by every end-to-end empirical Bridge
certificate (A1 query IID, A1 training IID, A4 deterministic label fidelity, probability population). -/
def empiricalBridgeResidual {X Y O Θ U 𝒬 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬] {n : ℕ}
    (Q : Measure 𝒬) (f : X → Y) :
    ResidualAssumptions (BatchSetup X Y O Θ U n) where
  labels :=
    [ "A1:query-access-IID",
      "A1:train-access-IID",
      "A4:label-fidelity-deterministic",
      "population-probability-measure" ]
  holds := fun s =>
    IsProbabilityMeasure Q ∧
    Sampling.IID (dataLaw s) s.sampling ∧
    Task.Deterministic s.world.task f ∧
    IsProbabilityMeasure s.world.population

/-- **Step 1 + Step 2 Expected-Risk Empirical Bridge Guarantee (General Measurable Spaces):**
given an unknown empirical setup `s_emp : BatchSetup X Y O Θ U n` satisfying explicit
`empiricalBridgeResidual Q f`, if:
1. White-box verification certifies `[0, B]`-bounded jointly measurable loss and
   `C / (n * wd)`-uniform replace-one stability;
2. Black-box testing with `LocalToGlobal s_emp.world.population Q check R c` (`c ≠ ⊤`) runs
   `m_loc` IID queries from `Q` with threshold `τ` and slack `t ≥ 0`;
3. Every exact measurable target `g ∈ R` has expected trained risk at most `b`;
then accepting while the unknown setup's expected trained risk exceeds the `n`-independent ceiling
`b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal` has probability at most
`exp (-2 * m_loc * t²)`. -/
theorem empirical_bridge_expected_risk_guarantee
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    (s_emp : BatchSetup X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hf : Measurable f)
    (hres : (empiricalBridgeResidual (O := O) (Θ := Θ) (U := U) (n := n) Q f).holds s_emp)
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hR_meas : ∀ g ∈ R, Measurable g)
    (hL : LocalToGlobal s_emp.world.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t : ℝ}
    (hC : 0 ≤ C) (hwd : 0 < wd) (ht : 0 ≤ t)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s_emp (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ pointLossReal s_emp θ z ∧ pointLossReal s_emp θ z ≤ B)
    (hstab : UniformReplaceOneStable A (pointLossReal s_emp) (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R, (hg : Measurable g) →
      ∫ S, risk (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s_emp) (A S)
        ∂(sampleLaw (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b) :
    sampleLaw Q m_loc
        {qs | Bridge.Accepts check f τ qs ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal <
            ∫ S, realRisk s_emp (A S) ∂s_emp.sampling} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) := by
  rcases hres with ⟨hQ, hiid, hdet, hpop⟩
  have : IsProbabilityMeasure Q := hQ
  have : IsProbabilityMeasure s_emp.world.population := hpop
  have hmk : IsMarkovKernel s_emp.world.task := by
    have htask_eq : s_emp.world.task = Kernel.deterministic f hf := by
      ext x u
      rw [hdet x, Kernel.deterministic_apply]
    rw [htask_eq]
    infer_instance
  refine (measure_mono ?_).trans (locate (τ := τ) hL hE ht m_loc)
  rintro qs ⟨hacc, hbad⟩
  refine ⟨hacc, ?_⟩
  by_contra hle
  have hdist : distToSet s_emp.world.population f R ≤ c * ENNReal.ofReal (τ + t) := not_lt.mp hle
  have hnear : s_emp ∈ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : BatchRegion X Y O Θ U n) :=
    ⟨f, hdet, hdist⟩
  have hε_ne : c * ENNReal.ofReal (τ + t) ≠ ⊤ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
  have htr := trained_learner_nearDetTask_transfer s_emp hiid hR_meas hε_ne hnear
    A hmeas hbound hstab hβ_nn hR
  have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hwd_ne : wd ≠ 0 := ne_of_gt hwd
    field_simp [hn_ne, hwd_ne]
  rw [hcancel] at htr
  linarith

/-- **Inhabitant of `Problems.CoupledEmpiricalBridgeContract` for Localization × Training (`μ_loc × μ_train`):**
packages the coupled product space `(sampleLaw Q m_loc).prod s_emp.sampling` on arbitrary measurable
spaces `(X, Y)` with explicit `ResidualAssumptions` (`empiricalBridgeResidual Q f`), localization
tail `exp (-2 * m_loc * t²)`, and any training-sample deviation tail `δ_train`. -/
def empiricalBridgeCoupledContract
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    (s_emp : BatchSetup X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hf : Measurable f)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure s_emp.sampling]
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hR_meas : ∀ g ∈ R, Measurable g)
    (hL : LocalToGlobal s_emp.world.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t η : ℝ} {δ_train : ℝ≥0∞}
    (hC : 0 ≤ C) (hwd : 0 < wd) (ht : 0 ≤ t)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s_emp (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ pointLossReal s_emp θ z ∧ pointLossReal s_emp θ z ≤ B)
    (hstab : UniformReplaceOneStable A (pointLossReal s_emp) (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R, (hg : Measurable g) →
      ∫ S, risk (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s_emp) (A S)
        ∂(sampleLaw (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b)
    (htrain : s_emp.sampling
        {S | (∫ S', realRisk s_emp (A S') ∂s_emp.sampling) + η < realRisk s_emp (A S)} ≤
      δ_train) :
    CoupledEmpiricalBridgeContract (Fin m_loc → 𝒬) (Fin n → X × Y) where
  μ₁ := sampleLaw Q m_loc
  μ₂ := s_emp.sampling
  prob₁ := inferInstance
  prob₂ := inferInstance
  accept₁ := {qs | Bridge.Accepts check f τ qs}
  accept₂ := Set.univ
  bad₁ := {qs | Bridge.Accepts check f τ qs ∧
    c * ENNReal.ofReal (τ + t) < distToSet s_emp.world.population f R}
  bad₂ := {S | (∫ S', realRisk s_emp (A S') ∂s_emp.sampling) + η < realRisk s_emp (A S)}
  jointBad := {p | b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η <
    realRisk s_emp (A p.2)}
  δ₁ := ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2))
  δ₂ := δ_train
  residual := (empiricalBridgeResidual (O := O) (Θ := Θ) (U := U) (n := n) Q f).holds s_emp
  residual_labels := (empiricalBridgeResidual (O := O) (Θ := Θ) (U := U) (n := n) Q f).labels
  bound₁ := fun _ => locate (τ := τ) hL hE ht m_loc
  bound₂ := fun _ => htrain
  joint_subset := fun hres => by
    rcases hres with ⟨_, hiid, hdet, hpop⟩
    have : IsProbabilityMeasure s_emp.world.population := hpop
    have hmk : IsMarkovKernel s_emp.world.task := by
      have htask_eq : s_emp.world.task = Kernel.deterministic f hf := by
        ext x u
        rw [hdet x, Kernel.deterministic_apply]
      rw [htask_eq]
      infer_instance
    rintro ⟨qs, S⟩ ⟨⟨hacc, _⟩, hbad⟩
    by_cases hfar : c * ENNReal.ofReal (τ + t) < distToSet s_emp.world.population f R
    · exact Or.inl ⟨⟨hacc, hfar⟩, trivial⟩
    · refine Or.inr ⟨trivial, ?_⟩
      have hdist : distToSet s_emp.world.population f R ≤ c * ENNReal.ofReal (τ + t) :=
        not_lt.mp hfar
      have hnear : s_emp ∈ (NearDetTask (c * ENNReal.ofReal (τ + t)) R : BatchRegion X Y O Θ U n) :=
        ⟨f, hdet, hdist⟩
      have hε_ne : c * ENNReal.ofReal (τ + t) ≠ ⊤ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
      have htr := trained_learner_nearDetTask_transfer s_emp hiid hR_meas hε_ne hnear
        A hmeas hbound hstab hβ_nn hR
      have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hwd_ne : wd ≠ 0 := ne_of_gt hwd
        field_simp [hn_ne, hwd_ne]
      rw [hcancel] at htr
      change (∫ S', realRisk s_emp (A S') ∂s_emp.sampling) + η < realRisk s_emp (A S)
      change b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < realRisk s_emp (A S)
        at hbad
      linarith

/-- **Generic Coupled Product-Space Union Bound (`μ_loc × μ_train`, General Measurable Spaces):**
direct corollary of `Problems.CoupledEmpiricalBridgeContract.joint_failure_le` on
`empiricalBridgeCoupledContract`. -/
theorem empirical_bridge_coupled_union_bound
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    (s_emp : BatchSetup X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hf : Measurable f)
    (hres : (empiricalBridgeResidual (O := O) (Θ := Θ) (U := U) (n := n) Q f).holds s_emp)
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hR_meas : ∀ g ∈ R, Measurable g)
    (hL : LocalToGlobal s_emp.world.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t η : ℝ} {δ_train : ℝ≥0∞}
    (hC : 0 ≤ C) (hwd : 0 < wd) (ht : 0 ≤ t)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => pointLossReal s_emp (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ pointLossReal s_emp θ z ∧ pointLossReal s_emp θ z ≤ B)
    (hstab : UniformReplaceOneStable A (pointLossReal s_emp) (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R, (hg : Measurable g) →
      ∫ S, risk (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s_emp) (A S)
        ∂(sampleLaw (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b)
    (htrain : s_emp.sampling
        {S | (∫ S', realRisk s_emp (A S') ∂s_emp.sampling) + η < realRisk s_emp (A S)} ≤
      δ_train) :
    ((sampleLaw Q m_loc).prod s_emp.sampling)
        {p | Bridge.Accepts check f τ p.1 ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < realRisk s_emp (A p.2)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) + δ_train := by
  have hQ : IsProbabilityMeasure Q := hres.1
  have hpop : IsProbabilityMeasure s_emp.world.population := hres.2.2.2
  have hmk : IsMarkovKernel s_emp.world.task := by
    have htask_eq : s_emp.world.task = Kernel.deterministic f hf := by
      ext x u
      rw [hres.2.2.1 x, Kernel.deterministic_apply]
    rw [htask_eq]
    infer_instance
  have hprobData : IsProbabilityMeasure (dataLaw s_emp) := by
    unfold dataLaw World.dataLaw
    infer_instance
  have hprobSamp : IsProbabilityMeasure s_emp.sampling := by
    rw [hres.2.1]
    infer_instance
  let c_emp := empiricalBridgeCoupledContract (m_loc := m_loc) (τ := τ) hn s_emp Q f hf hc
    hR_meas hL hE A hC hwd ht hmeas hbound hstab hR htrain
  have hset :
      {p : (Fin m_loc → 𝒬) × (Fin n → X × Y) |
        Bridge.Accepts check f τ p.1 ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < realRisk s_emp (A p.2)} =
        (c_emp.accept₁ ×ˢ c_emp.accept₂) ∩ c_emp.jointBad := by
    ext p
    simp [c_emp, empiricalBridgeCoupledContract]
  rw [hset]
  exact c_emp.joint_failure_le hres

/-- **Unified End-to-End Empirical Prediction Theorem (`empirical_bridge_end_to_end_guarantee`):**
on the **single coupled product probability space `(sampleLaw Q m_loc).prod s_emp.sampling`** of
black-box localization queries and IID training samples for an UNKNOWN empirical task `s_emp`:
- **Step 1 (White-box, `ε = 0, δ = 0`):** verifies `[0, B]`-bounded loss and `C / (n * wd)`-uniform
  algorithmic stability (`0 < C`, `0 < wd`, `1 ≤ n`);
- **Step 2 (Black-box localization on `m_loc` queries):** certifies `s_emp ∈ NearDetTask ε_hat R`
  with `ε_hat = c * ENNReal.ofReal (τ + t)` outside probability `δ_loc = exp (-2 * m_loc * t²)`;
- **Step 3 (Coupled trained-learner transfer + McDiarmid stability concentration):** lifts any
  formal-region expected risk ceiling `b` on `R` to a **high-probability guarantee on the realized
  trained model `A S`**:
  `realRisk s_emp (A S) ≤ b + (B + C / wd) * ε_hat.toReal + η`
  except on a joint bad event of probability at most
  `exp (-2 * m_loc * t²) + exp (-2 * n * wd² * η² / C²)`,
while explicitly carrying `empiricalBridgeResidual Q f`. -/
theorem empirical_bridge_end_to_end_guarantee
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (s_emp : BatchSetup X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hres : (empiricalBridgeResidual (O := O) (Θ := Θ) (U := U) (n := n) Q f).holds s_emp)
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : LocalToGlobal s_emp.world.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t η : ℝ}
    (hC : 0 < C) (hwd : 0 < wd) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hbound : ∀ θ z, 0 ≤ pointLossReal s_emp θ z ∧ pointLossReal s_emp θ z ≤ B)
    (hstab : UniformReplaceOneStable A (pointLossReal s_emp) (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R, (hg : Measurable g) →
      ∫ S, risk (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s_emp) (A S)
        ∂(sampleLaw (s_emp.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b) :
    ((sampleLaw Q m_loc).prod s_emp.sampling)
        {p | Bridge.Accepts check f τ p.1 ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < realRisk s_emp (A p.2)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) +
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2)) := by
  have hpop : IsProbabilityMeasure s_emp.world.population := hres.2.2.2
  have hmk : IsMarkovKernel s_emp.world.task := by
    have htask_eq : s_emp.world.task = Kernel.deterministic f (measurable_of_countable f) := by
      ext x u
      rw [hres.2.2.1 x, Kernel.deterministic_apply]
    rw [htask_eq]
    infer_instance
  have hprobData : IsProbabilityMeasure (dataLaw s_emp) := by
    unfold dataLaw World.dataLaw
    infer_instance
  refine empirical_bridge_coupled_union_bound hn s_emp Q f (measurable_of_countable f) hres hc
    (fun g _ => measurable_of_countable g) hL hE A hC.le hwd ht (measurable_of_countable _)
    hbound hstab hR ?_
  rw [hres.2.1]
  refine (measure_mono ?_).trans
    (ridge_stability_risk_concentration (dataLaw s_emp) hn A (pointLossReal s_emp) hC hwd hη hstab)
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  exact le_of_lt hS

end CoupledEndToEndBridge

/-! ## Section 3: Quantitative Tightness & Non-Vacuity Diagnostics -/

section TightnessDiagnostics

/-- **Exact Non-Vacuity Regime Threshold:**
for a positive transfer factor `B + C / wd > 0` and any baseline ceiling `τ_base`, the
`n`-independent ridge stability transferred bound `b + (B + C / wd) * ε` is strictly informative
(`< τ_base`) if and only if `ε < (τ_base - b) / (B + C / wd)`. -/
theorem nonvacuous_regime_iff {b B C wd ε τ_base : ℝ}
    (hpos : 0 < B + C / wd) :
    b + (B + C / wd) * ε < τ_base ↔ ε < (τ_base - b) / (B + C / wd) := by
  rw [lt_div_iff₀ hpos, mul_comm]
  constructor <;> intro h <;> linarith

/-- **Naive Dataset-TV Vacuity Threshold:**
for any `[0, B]`-bounded loss (`B > 0`) and any positive localization radius `ε > 0`, as soon as
the sample size satisfies `(τ_base - b) / (B * ε) - 1 ≤ n`, the naive dataset-TV transferred bound
`b + B * (n + 1) * ε` becomes vacuous (`≥ τ_base`). -/
theorem naive_tv_vacuous_of_sample_size {b B ε τ_base : ℝ} {n : ℕ}
    (hB : 0 < B) (hε : 0 < ε)
    (hn : (τ_base - b) / (B * ε) - 1 ≤ (n : ℝ)) :
    τ_base ≤ b + B * ((n : ℝ) + 1) * ε := by
  have hBe : 0 < B * ε := mul_pos hB hε
  have h1 : (τ_base - b) / (B * ε) ≤ (n : ℝ) + 1 := by linarith
  have h2 : τ_base - b ≤ ((n : ℝ) + 1) * (B * ε) := (div_le_iff₀ hBe).mp h1
  linarith

/-- **Strict Quantitative Separation (`n`-Independent Stability Transfer vs. Naive Dataset-TV):**
whenever `b < τ_base`, `0 < B`, `0 ≤ C`, `0 < wd`, and `0 < ε < (τ_base - b) / (B + C / wd)`:
1. The `n`-independent ridge stability transferred bound remains **strictly non-vacuous**
   (`b + (B + C / wd) * ε < τ_base`) for ALL sample sizes `n ≥ 1`;
2. Whenever `C / (B * wd) < n`, stability transfer is **strictly tighter** than naive dataset-TV
   (`b + (B + C / wd) * ε < b + B * (n + 1) * ε`);
3. As `n → ∞`, the naive dataset-TV transferred bound diverges to `+∞`. -/
theorem ridge_vs_naive_tv_strict_separation {b B C wd ε τ_base : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hwd : 0 < wd) (hε_pos : 0 < ε)
    (hε_lt : ε < (τ_base - b) / (B + C / wd)) :
    (b + (B + C / wd) * ε < τ_base) ∧
    (∀ n : ℕ, C / (B * wd) < (n : ℝ) →
      b + (B + C / wd) * ε < b + B * ((n : ℝ) + 1) * ε) ∧
    Filter.Tendsto (fun n : ℕ => b + B * ((n : ℝ) + 1) * ε) Filter.atTop Filter.atTop := by
  have hcoef_pos : 0 < B + C / wd := add_pos_of_pos_of_nonneg hB (div_nonneg hC hwd.le)
  refine ⟨(nonvacuous_regime_iff hcoef_pos).mpr hε_lt, ?_, ?_⟩
  · intro n hn
    have hBwd : 0 < B * wd := mul_pos hB hwd
    have hC_lt : C < (n : ℝ) * (B * wd) := (div_lt_iff₀ hBwd).mp hn
    have hdiv_lt : C / wd < B * (n : ℝ) := by
      rw [div_lt_iff₀ hwd]
      linarith
    have hfac_lt : B + C / wd < B * ((n : ℝ) + 1) := by linarith
    have hmul_lt : (B + C / wd) * ε < B * ((n : ℝ) + 1) * ε :=
      mul_lt_mul_of_pos_right hfac_lt hε_pos
    linarith
  · rw [Filter.tendsto_atTop_atTop]
    intro M
    have hBe : 0 < B * ε := mul_pos hB hε_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((M - b) / (B * ε))
    refine ⟨N, fun n hn => ?_⟩
    have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : (M - b) / (B * ε) ≤ (n : ℝ) + 1 := by linarith
    have h2 : M - b ≤ ((n : ℝ) + 1) * (B * ε) := (div_le_iff₀ hBe).mp h1
    linarith

/-- **Asymptotic Tightness-Ratio Divergence:**
the ratio of the naive dataset-TV transfer penalty `B * (n + 1) * ε` to the `n`-independent ridge
stability penalty `(B + C / wd) * ε` diverges to `+∞` as `n → ∞`. -/
theorem ridge_vs_naive_tv_ratio_tendsto_atTop {B C wd ε : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hwd : 0 < wd) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ => (B * ((n : ℝ) + 1) * ε) / ((B + C / wd) * ε))
      Filter.atTop Filter.atTop := by
  have hcoef_pos : 0 < B + C / wd := add_pos_of_pos_of_nonneg hB (div_nonneg hC hwd.le)
  have hslope_pos : 0 < B / (B + C / wd) := div_pos hB hcoef_pos
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (B / (B + C / wd)))
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hsimp : (B * ((n : ℝ) + 1) * ε) / ((B + C / wd) * ε) =
      (B / (B + C / wd)) * ((n : ℝ) + 1) := by
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have hc_ne : B + C / wd ≠ 0 := ne_of_gt hcoef_pos
    field_simp [hε_ne, hc_ne]
  rw [hsimp]
  have h1 : M ≤ (B / (B + C / wd)) * (N : ℝ) := by
    have := (div_lt_iff₀ hslope_pos).mp hN
    linarith
  nlinarith

end TightnessDiagnostics

/-! ## Section 4: First-Principles Empirical Ridge Expected-Risk Upper Bound (General Measurable `X`) -/

section GeneralRidgeRiskBound

private lemma abs_sum_mul_le_sqrt_mul_sqrt_emp {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    |∑ c : Y, u c * v c| ≤
      Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2) := by
  have hu : 0 ≤ ∑ c : Y, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ c : Y, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |∑ c : Y, u c * v c| ^ 2 ≤
      (Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) u v
  nlinarith [abs_nonneg (∑ c : Y, u c * v c),
    mul_nonneg (Real.sqrt_nonneg (∑ c : Y, (u c) ^ 2)) (Real.sqrt_nonneg (∑ c : Y, (v c) ^ 2))]

private lemma sqrt_sum_sq_sub_le_emp {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    Real.sqrt (∑ c : Y, (u c - v c) ^ 2) ≤
      Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by
  have hu : 0 ≤ ∑ c : Y, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ c : Y, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hexp : ∑ c : Y, (u c - v c) ^ 2 =
      (∑ c : Y, (u c) ^ 2) - 2 * (∑ c : Y, u c * v c) + (∑ c : Y, (v c) ^ 2) := by
    have hpt : ∀ c : Y, (u c - v c) ^ 2 = (u c) ^ 2 - 2 * (u c * v c) + (v c) ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have habs := abs_sum_mul_le_sqrt_mul_sqrt_emp u v
  linarith [neg_le_abs (∑ c : Y, u c * v c)]

private lemma sqrt_sum_sq_add_le_emp {Y : Type*} [Fintype Y] (u v : Y → ℝ) :
    Real.sqrt (∑ c : Y, (u c + v c) ^ 2) ≤
      Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by
  have hu : 0 ≤ ∑ c : Y, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ c : Y, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hexp : ∑ c : Y, (u c + v c) ^ 2 =
      (∑ c : Y, (u c) ^ 2) + 2 * (∑ c : Y, u c * v c) + (∑ c : Y, (v c) ^ 2) := by
    have hpt : ∀ c : Y, (u c + v c) ^ 2 = (u c) ^ 2 + 2 * (u c * v c) + (v c) ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith [(le_abs_self _).trans (abs_sum_mul_le_sqrt_mul_sqrt_emp u v)]

private lemma empRidgeMinimizerXY_oneHot_empRisk_le_half
    {X Y J : Type*} [Fintype Y] [Fintype J] [DecidableEq Y]
    {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd : ℝ} (hwd : 0 < wd) (S : Fin n → X × Y) :
    empRisk (ridgeSqLoss Φ oneHotLabelEnc) S (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) ≤
      1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have henc_eq : ∀ y : Y, ∑ c : Y, (oneHotLabelEnc y c) ^ 2 = 1 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
      intro c; split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  let S_enc : Fin n → X × (Y → ℝ) := fun i => ((S i).1, oneHotLabelEnc (S i).2)
  let W_S : Y → J → ℝ := empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S
  have hquad := empRidgeLoss_exact_quadratic_identity Φ wd S_enc W_S (fun _ _ => 0)
  have hgrad0 : frobInner (empRidgeGrad Φ wd S_enc W_S) (fun c j => (0 : ℝ) - W_S c j) = 0 := by
    unfold frobInner
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
    rw [empRidgeMinimizerXY_grad_eq_zero hn Φ oneHotLabelEnc hwd S c j, zero_mul]
  have hrhs_nn :
      0 ≤ (1 / (2 * (n : ℝ))) *
            (∑ i : Fin n, ∑ c : Y,
              (spectralPred Φ (fun c' j => (0 : ℝ) - W_S c' j) (S_enc i).1 c) ^ 2) +
          (wd / 2) * frobNormSq (fun c j => (0 : ℝ) - W_S c j) := by
    refine add_nonneg ?_ (mul_nonneg (by positivity) (frobNormSq_nonneg _))
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hloss_le0 : empRidgeLoss Φ wd S_enc W_S ≤ empRidgeLoss Φ wd S_enc (fun _ _ => 0) := by
    linarith
  have hloss0 : empRidgeLoss Φ wd S_enc (fun _ _ => 0) = 1 / 2 := by
    unfold empRidgeLoss spectralPred frobNormSq
    have hzero_frob : (∑ y : Y, ∑ j : J, (0 : ℝ) ^ 2) = 0 := by simp
    have hpt : ∀ i : Fin n,
        ∑ c : Y, ((∑ j : J, (0 : ℝ) * Φ (S_enc i).1 j) - (S_enc i).2 c) ^ 2 = 1 := by
      intro i
      have h1 : ∀ c : Y,
          ((∑ j : J, (0 : ℝ) * Φ (S_enc i).1 j) - (S_enc i).2 c) ^ 2 =
            ((S_enc i).2 c) ^ 2 := by
        intro c; simp
      simp_rw [h1]
      exact henc_eq (S i).2
    simp_rw [hpt, hzero_frob]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero,
      add_zero]
    field_simp [ne_of_gt hn_pos]
  have hemp_eq : empRisk (ridgeSqLoss Φ oneHotLabelEnc) S W_S =
      empRidgeLoss Φ wd S_enc W_S - (wd / 2) * frobNormSq W_S := by
    unfold empRisk ridgeSqLoss empRidgeLoss
    simp only [S_enc, ← Finset.mul_sum]
    field_simp [ne_of_gt hn_pos]
    ring
  have hreg_nn : 0 ≤ (wd / 2) * frobNormSq W_S :=
    mul_nonneg (by positivity) (frobNormSq_nonneg _)
  linarith

private lemma empRidgeMinimizerXY_oneHot_res_le
    {X Y J : Type*} [Fintype Y] [Fintype J] [DecidableEq Y]
    {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (S : Fin n → X × Y) (z : X × Y) :
    Real.sqrt (∑ c : Y,
        (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c -
          oneHotLabelEnc z.2 c) ^ 2) ≤
      1 + Real.sqrt R_sq / Real.sqrt wd := by
  have henc_eq : ∀ y : Y, ∑ c : Y, (oneHotLabelEnc y c) ^ 2 = 1 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
      intro c; split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  have hW_norm := empRidgeMinimizerXY_frobNormSq_le hn Φ oneHotLabelEnc hwd (B_y := 1)
    (by norm_num) (fun y => by rw [henc_eq y]; norm_num) S
  have hpred_sq :
      ∑ c : Y, (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2 ≤
        (Real.sqrt R_sq / Real.sqrt wd) ^ 2 := by
    calc ∑ c : Y, (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2
        ≤ R_sq * frobNormSq (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) :=
          spectralPred_sq_sum_le Φ _ z.1 (hΦ z.1)
      _ ≤ R_sq * (1 ^ 2 / wd) := mul_le_mul_of_nonneg_left hW_norm hR
      _ = (Real.sqrt R_sq / Real.sqrt wd) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hR, Real.sq_sqrt hwd.le, one_pow]
          ring
  have hpred_norm :
      Real.sqrt (∑ c : Y, (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2) ≤
        Real.sqrt R_sq / Real.sqrt wd := by
    calc Real.sqrt _
        ≤ Real.sqrt ((Real.sqrt R_sq / Real.sqrt wd) ^ 2) := Real.sqrt_le_sqrt hpred_sq
      _ = Real.sqrt R_sq / Real.sqrt wd := Real.sqrt_sq (by positivity)
  calc Real.sqrt (∑ c : Y,
          (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c -
            oneHotLabelEnc z.2 c) ^ 2)
      ≤ Real.sqrt (∑ c : Y, (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2) +
        Real.sqrt (∑ c : Y, (oneHotLabelEnc z.2 c) ^ 2) := sqrt_sum_sq_sub_le_emp _ _
    _ ≤ Real.sqrt R_sq / Real.sqrt wd + 1 := by
        rw [henc_eq z.2, Real.sqrt_one]
        linarith
    _ = 1 + Real.sqrt R_sq / Real.sqrt wd := by ring

private lemma empRidgeMinimizerXY_oneHot_uniformStable
    {X Y J : Type*} [Fintype Y] [Fintype J] [DecidableEq Y]
    {n : ℕ} (hn : 1 ≤ n)
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    UniformReplaceOneStable (empRidgeMinimizerXY hn Φ (oneHotLabelEnc (Y := Y)) hwd)
      (ridgeSqLoss Φ (oneHotLabelEnc (Y := Y)))
      ((2 * R_sq * (1 + Real.sqrt R_sq / Real.sqrt wd) ^ 2) / ((n : ℝ) * wd)) := by
  set R : ℝ := Real.sqrt R_sq
  set M_err : ℝ := 1 + R / Real.sqrt wd
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
  have henc_eq : ∀ y : Y, ∑ c : Y, (oneHotLabelEnc y c) ^ 2 = 1 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
      intro c; split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  intro S i₀ z' z
  let W := empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S
  let W' := empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd (Function.update S i₀ z')
  let r : Y → ℝ := fun c => spectralPred Φ W z.1 c - oneHotLabelEnc z.2 c
  let r' : Y → ℝ := fun c => spectralPred Φ W' z.1 c - oneHotLabelEnc z.2 c
  have hdiff_eq : ridgeSqLoss Φ oneHotLabelEnc W z - ridgeSqLoss Φ oneHotLabelEnc W' z =
      (1 / 2 : ℝ) * ∑ c : Y, (r c + r' c) * (r c - r' c) := by
    dsimp only [ridgeSqLoss, r, r']
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => by ring
  have hadd_norm : Real.sqrt (∑ c : Y, (r c + r' c) ^ 2) ≤ 2 * M_err := by
    calc Real.sqrt (∑ c : Y, (r c + r' c) ^ 2)
        ≤ Real.sqrt (∑ c : Y, (r c) ^ 2) + Real.sqrt (∑ c : Y, (r' c) ^ 2) :=
          sqrt_sum_sq_add_le_emp r r'
      _ ≤ M_err + M_err :=
          add_le_add (empRidgeMinimizerXY_oneHot_res_le hn Φ hwd hR hΦ S z)
            (empRidgeMinimizerXY_oneHot_res_le hn Φ hwd hR hΦ (Function.update S i₀ z') z)
      _ = 2 * M_err := by ring
  have hsub_pred : ∀ c : Y, r c - r' c =
      spectralPred Φ (fun c' j => W c' j - W' c' j) z.1 c := by
    intro c
    dsimp only [r, r']
    unfold spectralPred
    have h1 : (∑ j : J, W c j * Φ z.1 j) - (∑ j : J, W' c j * Φ z.1 j) =
        ∑ j : J, (W c j - W' c j) * Φ z.1 j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsub_norm : Real.sqrt (∑ c : Y, (r c - r' c) ^ 2) ≤
      R * ((2 * R * M_err) / ((n : ℝ) * wd)) := by
    have hsq_le : ∑ c : Y, (r c - r' c) ^ 2 ≤
        R_sq * frobNormSq (fun c' j => W c' j - W' c' j) := by
      simp_rw [hsub_pred]
      exact spectralPred_sq_sum_le Φ _ z.1 (hΦ z.1)
    have hfrob := empRidgeMinimizerXY_replaceOne_frob_le hn Φ oneHotLabelEnc hwd hR
      (B_y := 1) (by norm_num) hΦ (fun y => by rw [henc_eq y]; norm_num) S i₀ z'
    have hfrob' :
        Real.sqrt (frobNormSq (fun c' j => W c' j - W' c' j)) ≤
          (2 * R * M_err) / ((n : ℝ) * wd) := by
      convert hfrob using 1
      dsimp only [R, M_err]
      ring
    calc Real.sqrt (∑ c : Y, (r c - r' c) ^ 2)
        ≤ Real.sqrt (R_sq * frobNormSq (fun c' j => W c' j - W' c' j)) := Real.sqrt_le_sqrt hsq_le
      _ = R * Real.sqrt (frobNormSq (fun c' j => W c' j - W' c' j)) := Real.sqrt_mul hR _
      _ ≤ R * ((2 * R * M_err) / ((n : ℝ) * wd)) :=
          mul_le_mul_of_nonneg_left hfrob' hR_nn
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∑ c : Y, (r c + r' c) * (r c - r' c)|
      ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ c : Y, (r c + r' c) ^ 2) *
          Real.sqrt (∑ c : Y, (r c - r' c) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_sum_mul_le_sqrt_mul_sqrt_emp _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((2 * M_err) * (R * ((2 * R * M_err) / ((n : ℝ) * wd)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hadd_norm hsub_norm (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
    _ = (2 * (R * R) * M_err ^ 2) / ((n : ℝ) * wd) := by ring
    _ = (2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd) := by rw [Real.mul_self_sqrt hR]

private lemma expected_risk_le_of_empRisk_and_stab
    {Z Θ : Type*} [MeasurableSpace Z] {n : ℕ} (hn : 1 ≤ n)
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (A : (Fin n → Z) → Θ) (L : Θ → Z → ℝ) {B β c : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => L (A p.1) p.2))
    (hbound : ∀ S z, |L (A S) z| ≤ B)
    (hstab : UniformReplaceOneStable A L β)
    (hemp : ∀ S, empRisk L S (A S) ≤ c) :
    ∫ S, risk ρ L (A S) ∂(sampleLaw ρ n) ≤ c + β := by
  have hint_prod : Integrable (fun p : (Fin n → Z) × Z => L (A p.1) p.2)
      ((sampleLaw ρ n).prod ρ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hbound p.1 p.2)
  have hint_emp_i : ∀ i : Fin n, Integrable (fun S : Fin n → Z => L (A S) (S i))
      (sampleLaw ρ n) := by
    intro i
    have hmi : Measurable (fun S : Fin n → Z => L (A S) (S i)) :=
      hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))
    exact Integrable.of_bound hmi.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S => by rw [Real.norm_eq_abs]; exact hbound S (S i))
  have hgen := uniformStability_expected_genGap_le_general hn ρ A L hstab hint_prod hint_emp_i
  have hint_risk : Integrable (fun S => risk ρ L (A S)) (sampleLaw ρ n) := by
    simpa [risk] using hint_prod.integral_prod_left
  have hint_emp : Integrable (fun S => empRisk L S (A S)) (sampleLaw ρ n) := by
    unfold empRisk
    exact (integrable_finsetSum Finset.univ fun i _ => hint_emp_i i).const_mul (n : ℝ)⁻¹
  have hgap :
      (∫ S, risk ρ L (A S) ∂(sampleLaw ρ n)) -
      (∫ S, empRisk L S (A S) ∂(sampleLaw ρ n)) ≤ β := by
    rw [← integral_sub hint_risk hint_emp]
    exact (le_abs_self _).trans hgen
  have hemp_int : ∫ S, empRisk L S (A S) ∂(sampleLaw ρ n) ≤ c := by
    calc ∫ S, empRisk L S (A S) ∂(sampleLaw ρ n)
        ≤ ∫ _S, c ∂(sampleLaw ρ n) := integral_mono hint_emp (integrable_const _) hemp
      _ = c := by
          rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  linarith

/-- **First-Principles Expected-Risk Upper Bound for Empirical Ridge (General Measurable `X`):**
for ANY measurable input space `X`, feature map `Φ` with `‖Φ(x)‖² ≤ R_sq`, one-hot label encoding
(`B_y = 1`), weight decay `wd > 0`, and ANY probability law `ρ` on `X × Y`, optimality of
`empRidgeMinimizerXY` relative to `W = 0` (`empRisk ≤ 1 / 2`) combined with general-space
Bousquet–Elisseeff stability (`StabilityTransfer.uniformStability_expected_genGap_le_general`)
proves `E_{S ~ ρ^⊗n}[risk_ρ (empRidgeMinimizerXY S)] ≤ 1 / 2 + (2 * R_sq * (1 + √R_sq / √wd)²) / (n * wd)`. -/
theorem empRidgeMinimizerXY_expected_risk_le_half_add_stability
    {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [Fintype J] [DecidableEq Y]
    [MeasurableSpace Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) =>
      ridgeSqLoss Φ oneHotLabelEnc (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd p.1) p.2)) :
    ∫ S, risk ρ (ridgeSqLoss Φ oneHotLabelEnc) (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S)
        ∂(sampleLaw ρ n) ≤
      (1 / 2 : ℝ) +
        (2 * R_sq * (1 + Real.sqrt R_sq / Real.sqrt wd) ^ 2) / ((n : ℝ) * wd) := by
  set M_err : ℝ := 1 + Real.sqrt R_sq / Real.sqrt wd
  have hbound_raw : ∀ (S : Fin n → X × Y) (z : X × Y),
      |ridgeSqLoss Φ oneHotLabelEnc (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z| ≤
        M_err ^ 2 / 2 := by
    intro S z
    dsimp only [ridgeSqLoss]
    have hsum_nn : 0 ≤ ∑ c : Y,
        (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c -
          oneHotLabelEnc z.2 c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg (by positivity)]
    have hsq : ∑ c : Y,
        (spectralPred Φ (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S) z.1 c -
          oneHotLabelEnc z.2 c) ^ 2 ≤ M_err ^ 2 := by
      rw [← Real.sq_sqrt hsum_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (empRidgeMinimizerXY_oneHot_res_le hn Φ hwd hR hΦ S z) 2
    linarith
  exact expected_risk_le_of_empRisk_and_stab hn ρ
    (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd)
    (ridgeSqLoss Φ oneHotLabelEnc)
    hmeas hbound_raw
    (empRidgeMinimizerXY_oneHot_uniformStable hn Φ hwd hR hΦ)
    (empRidgeMinimizerXY_oneHot_empRisk_le_half hn Φ hwd)

/-- Finite-input specialization of `empRidgeMinimizerXY_expected_risk_le_half_add_stability`. -/
theorem empRidgeMinimizerXY_expected_risk_le_half_add_stability_fintype
    {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    ∫ S, risk ρ (ridgeSqLoss Φ oneHotLabelEnc) (empRidgeMinimizerXY hn Φ oneHotLabelEnc hwd S)
        ∂(sampleLaw ρ n) ≤
      (1 / 2 : ℝ) +
        (2 * R_sq * (1 + Real.sqrt R_sq / Real.sqrt wd) ^ 2) / ((n : ℝ) * wd) :=
  empRidgeMinimizerXY_expected_risk_le_half_add_stability hn ρ Φ hwd hR hΦ (measurable_of_countable _)

end GeneralRidgeRiskBound

/-! ## Section 5: Structure-Free Held-Out Certificates (Folded from `Bridge/Demo/RealWorld.lean`) -/

section StructureFreeHeldOut

/-- **Structure-free fixed-threshold held-out certificate** on `Objects.BatchSetup` (folded from
`Bridge/Demo/RealWorld.lean`): for any probability population and any Markov task kernel, if
`s.sampling` is `n` IID draws from `dataLaw s` and `pointLossReal s θ` is `{0, 1}`-valued and
measurable, then `binomCdf n k p ≤ δ` and `n * q ≤ k` imply
`s.sampling {S | realEmpRisk s S θ ≤ q ∧ p < realRisk s θ} ≤ ENNReal.ofReal δ`. -/
theorem heldout_certificate {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure s.world.population] [IsMarkovKernel s.world.task]
    (hS : Sampling.IID (dataLaw s) s.sampling) {θ : Θ}
    (h01 : ∀ z, pointLossReal s θ z = 0 ∨ pointLossReal s θ z = 1)
    (hmeas : Measurable (pointLossReal s θ))
    {k : ℕ} {p q δ : ℝ} (hp : 0 ≤ p) (hq : (n : ℝ) * q ≤ (k : ℝ))
    (hcdf : binomCdf n k p ≤ δ) :
    s.sampling {S | realEmpRisk s S θ ≤ q ∧ p < realRisk s θ} ≤ ENNReal.ofReal δ := by
  have hprobData : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw World.dataLaw
    infer_instance
  rw [hS]
  exact testSet_bound h01 hmeas hp hq hcdf

/-- **Structure-free Clopper–Pearson certificate** on `Objects.BatchSetup` (folded from
`Bridge/Demo/RealWorld.lean`), uniform in the observed error count: with probability at least
`1 - δ` over the IID held-out set, the observed error count of `θ` is not in the lower `δ`-tail
of `Binomial(n, realRisk s θ)`. -/
theorem heldout_clopperPearson {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure s.world.population] [IsMarkovKernel s.world.task]
    (hS : Sampling.IID (dataLaw s) s.sampling) {θ : Θ}
    (h01 : ∀ z, pointLossReal s θ z = 0 ∨ pointLossReal s θ z = 1)
    (hmeas : Measurable (pointLossReal s θ)) (δ : ℝ) :
    s.sampling {S | binomCdf n (numErrors (pointLossReal s) S θ) (realRisk s θ) ≤ δ} ≤
      ENNReal.ofReal δ := by
  have hprobData : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw World.dataLaw
    infer_instance
  rw [hS]
  exact clopperPearson h01 hmeas δ

end StructureFreeHeldOut

/-! ## Section 6: Task-Agnostic `EmpiricalDatasetLocalizationCert` & Coupled Held-Out + IPM Contract -/

section EmpiricalDatasetBridge

/-- **Task-Agnostic Empirical Dataset Localization Certificate:**
packages an unknown reference law `refLaw` (`P`, e.g., held-out/source) and deployment law
`deployLaw` (`Q`), split sizes (`m_train`, `m_heldout`), finite `[0, 1]`-valued measurable test
battery `tests`, loss functional `loss`, and two-sample IPM tester parameters `(τ, s)`.
The IID sampling premises for `refLaw` and `deployLaw` are explicitly untestable residual
assumptions (`empirical_dataset_iid_vs_mixture_untestable`). -/
structure EmpiricalDatasetLocalizationCert (Z Θ : Type*) [MeasurableSpace Z] where
  refLaw : Measure Z
  deployLaw : Measure Z
  refProb : IsProbabilityMeasure refLaw
  deployProb : IsProbabilityMeasure deployLaw
  m_train : ℕ
  m_heldout : ℕ
  tests : Finset (Z → ℝ)
  loss : Θ → Z → ℝ
  ht : ∀ t ∈ tests, Measurable t
  hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc (0 : ℝ) 1
  τ : ℝ
  s : ℝ
  hτ : 0 ≤ τ
  hs : 0 ≤ s

instance instIsProbabilityMeasureRef {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ) : IsProbabilityMeasure cert.refLaw :=
  cert.refProb

instance instIsProbabilityMeasureDeploy {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ) : IsProbabilityMeasure cert.deployLaw :=
  cert.deployProb

/-- **Two-Sample IPM Soundness & Simultaneous Risk Transfer for `EmpiricalDatasetLocalizationCert`:**
wrapping `Theorems.Bridge.Sampling.{soundness, risk_transfer}` (valid for ALL `m : ℕ`). -/
theorem empirical_dataset_ipm_soundness_and_transfer
    {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ) (m : ℕ) :
    (twoSampleLaw cert.refLaw cert.deployLaw m
        {x | Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) x ∧
          ENNReal.ofReal (cert.τ + 2 * cert.s) <
            ipmDist (battery cert.tests cert.ht cert.hb) cert.refLaw cert.deployLaw} ≤
      4 * (cert.tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * cert.s ^ 2))) ∧
    (1 - 4 * (cert.tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * cert.s ^ 2)) ≤
      twoSampleLaw cert.refLaw cert.deployLaw m
        {x | Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) x →
          ∀ θ, cert.loss θ ∈ cert.tests →
            |risk cert.refLaw cert.loss θ - risk cert.deployLaw cert.loss θ| ≤
              cert.τ + 2 * cert.s}) :=
  ⟨Sampling.soundness cert.hs cert.hτ cert.ht cert.hb,
    Sampling.risk_transfer cert.hs cert.hτ cert.ht cert.hb cert.loss⟩

/-- **Inhabitant of `Problems.CoupledEmpiricalBridgeContract` for Held-Out Binomial × Two-Sample IPM:**
on the single product probability space
`(sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm)`, combines
exact binomial held-out certification (`BinomialTail.testSet_bound`) with two-sample IPM shift
testing (`Theorems.Bridge.Sampling.soundness`), explicitly carrying the untestable residual
assumptions (A1 IID held-out & two-sample access, A2 frozen post-train hypothesis, A4 label
fidelity). Valid for ALL `n_held, m_ipm : ℕ`. -/
def heldoutIPMCoupledContract
    {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ)
    (n_held m_ipm k : ℕ) (θ₀ : Θ) (p_cert q δ_held : ℝ) :
    CoupledEmpiricalBridgeContract (Fin n_held → Z) ((Fin m_ipm → Z) × (Fin m_ipm → Z)) where
  μ₁ := sampleLaw cert.refLaw n_held
  μ₂ := twoSampleLaw cert.refLaw cert.deployLaw m_ipm
  prob₁ := inferInstance
  prob₂ := by unfold twoSampleLaw; infer_instance
  accept₁ := {s | empRisk cert.loss s θ₀ ≤ q}
  accept₂ := {x | Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) x}
  bad₁ := {s | empRisk cert.loss s θ₀ ≤ q ∧ p_cert < risk cert.refLaw cert.loss θ₀}
  bad₂ := {x | Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) x ∧
    ENNReal.ofReal (cert.τ + 2 * cert.s) <
      ipmDist (battery cert.tests cert.ht cert.hb) cert.refLaw cert.deployLaw}
  jointBad := {p | p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀}
  δ₁ := ENNReal.ofReal δ_held
  δ₂ := 4 * (cert.tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2))
  residual :=
    cert.loss θ₀ ∈ cert.tests ∧
    (∀ z, cert.loss θ₀ z = 0 ∨ cert.loss θ₀ z = 1) ∧
    0 ≤ p_cert ∧
    (n_held : ℝ) * q ≤ (k : ℝ) ∧
    binomCdf n_held k p_cert ≤ δ_held
  residual_labels :=
    [ "A1:heldout-IID-superpopulation",
      "A1:two-sample-IID-ref-and-deploy",
      "A2:frozen-posttrain-hypothesis-zero-leakage",
      "A4:label-fidelity-01-loss-in-battery" ]
  bound₁ := fun hres => by
    rcases hres with ⟨hθ₀, h01, hp, hq, hcdf⟩
    exact testSet_bound (D := cert.refLaw) (ℓ := cert.loss) (h := θ₀) (n := n_held) (k := k)
      h01 (cert.ht (cert.loss θ₀) hθ₀) hp hq hcdf
  bound₂ := fun _ =>
    Sampling.soundness (P := cert.refLaw) (Q := cert.deployLaw) (m := m_ipm)
      cert.hs cert.hτ cert.ht cert.hb
  joint_subset := fun hres => by
    rcases hres with ⟨hθ₀, _, _, _, _⟩
    rintro ⟨s, x⟩ ⟨⟨hemp, hacc⟩, hdep_gt⟩
    by_cases hrisk_ref : p_cert < risk cert.refLaw cert.loss θ₀
    · exact Or.inl ⟨⟨hemp, hrisk_ref⟩, trivial⟩
    · have href_le : risk cert.refLaw cert.loss θ₀ ≤ p_cert := not_lt.mp hrisk_ref
      by_cases hipm : ENNReal.ofReal (cert.τ + 2 * cert.s) <
          ipmDist (battery cert.tests cert.ht cert.hb) cert.refLaw cert.deployLaw
      · exact Or.inr ⟨trivial, ⟨hacc, hipm⟩⟩
      · exfalso
        have hipm_le : ipmDist (battery cert.tests cert.ht cert.hb) cert.refLaw cert.deployLaw ≤
            ENNReal.ofReal (cert.τ + 2 * cert.s) := not_lt.mp hipm
        have hgap_enn := (Sampling.risk_gap_le (P := cert.refLaw) (Q := cert.deployLaw)
          cert.ht cert.hb hθ₀).trans hipm_le
        have hgap : |risk cert.refLaw cert.loss θ₀ - risk cert.deployLaw cert.loss θ₀| ≤
            cert.τ + 2 * cert.s :=
          (ENNReal.ofReal_le_ofReal_iff (by linarith [cert.hτ, cert.hs])).mp hgap_enn
        have h1 : risk cert.deployLaw cert.loss θ₀ - risk cert.refLaw cert.loss θ₀ ≤
            cert.τ + 2 * cert.s := by
          rw [abs_sub_comm] at hgap
          exact (le_abs_self _).trans hgap
        change p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀ at hdep_gt
        linarith

/-- **Coupled Held-Out Binomial + Two-Sample IPM Deployment Transfer (`μ_held × μ_ipm`):**
direct corollary of `Problems.CoupledEmpiricalBridgeContract.joint_failure_le` on
`heldoutIPMCoupledContract` (valid for ALL `n_held, m_ipm : ℕ`). -/
theorem coupled_heldout_binomial_and_ipm_transfer
    {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ)
    {n_held m_ipm k : ℕ}
    {θ₀ : Θ} (hθ₀ : cert.loss θ₀ ∈ cert.tests)
    (h01 : ∀ z, cert.loss θ₀ z = 0 ∨ cert.loss θ₀ z = 1)
    {p_cert q δ_held : ℝ} (hp : 0 ≤ p_cert) (hq : (n_held : ℝ) * q ≤ (k : ℝ))
    (hcdf : binomCdf n_held k p_cert ≤ δ_held) :
    ((sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm))
        {p | empRisk cert.loss p.1 θ₀ ≤ q ∧
          Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) p.2 ∧
          p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀} ≤
      ENNReal.ofReal δ_held +
      4 * (cert.tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2)) := by
  let c_ipm := heldoutIPMCoupledContract cert n_held m_ipm k θ₀ p_cert q δ_held
  have hset :
      {p : (Fin n_held → Z) × ((Fin m_ipm → Z) × (Fin m_ipm → Z)) |
        empRisk cert.loss p.1 θ₀ ≤ q ∧
          Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) p.2 ∧
          p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀} =
        (c_ipm.accept₁ ×ˢ c_ipm.accept₂) ∩ c_ipm.jointBad := by
    ext p
    simp [c_ipm, heldoutIPMCoupledContract, and_assoc]
  rw [hset]
  exact c_ipm.joint_failure_le ⟨hθ₀, h01, hp, hq, hcdf⟩

/-- **Provably Untestable Residual Assumption (`IID` vs. `MixtureOfIID`):**
wrapping `Theorems.Bridge.Impossibility.mixtureOfIID_undetectable'`, any measurable dataset test
`φ` on `m` observations whose rejection rate is at most `α` under every IID law in `laws` ALSO
has rejection rate at most `α` under every non-IID mixture `S` of those laws — proving that the
IID assumption (A1) in `EmpiricalDatasetLocalizationCert` cannot be eliminated by finite-sample
testing. -/
theorem empirical_dataset_iid_vs_mixture_untestable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : ℕ)
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))} [IsProbabilityMeasure M]
    {S : BatchSampling X Y m}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin m → X × Y) → ℝ≥0∞} (hφ : Measurable φ)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ m) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α :=
  Impossibility.mixtureOfIID_undetectable' hM hS hφ hLevel

/-- Kernel-checked integer binomial tail witness for a `397`-sample held-out split with `16` errors,
exact Clopper–Pearson ceiling `303 / 5000 = 6.06%`, and confidence level `δ = 1 / 20`. -/
theorem heldout_tailNumerator_397_16_le :
    20 * tailNumerator 397 16 303 5000 ≤ 5000 ^ 397 := by decide +kernel

/-- Real binomial CDF witness (`binomCdf 397 16 (303 / 5000) ≤ 1 / 20`). -/
theorem heldout_binomCdf_397_16_le : binomCdf 397 16 (303 / 5000 : ℝ) ≤ 1 / 20 := by
  have h := (Nat.cast_le (α := ℝ)).2 heldout_tailNumerator_397_16_le
  rw [Nat.cast_mul, Nat.cast_pow] at h
  have hp : (303 / 5000 : ℝ) = ((303 : ℕ) : ℝ) / ((5000 : ℕ) : ℝ) := by norm_num
  rw [hp, binomCdf_div_eq _ _ (by norm_num) (by norm_num), div_le_iff₀ (by positivity)]
  generalize ((5000 : ℕ) : ℝ) ^ 397 = D at h ⊢
  push_cast at h
  linarith

private lemma forty_mul_exp_neg_le_one_div_twenty {x : ℝ} (hx : 7 ≤ x) :
    (40 : ℝ) * Real.exp (-x) ≤ (1 / 20 : ℝ) := by
  rw [Real.exp_neg]
  have hpow : (800 : ℝ) ≤ Real.exp 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 12
    have hnum : (800 : ℝ) ≤ ∑ i ∈ Finset.range 12, (7 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hsum
  have hexp_ge : (800 : ℝ) ≤ Real.exp x := hpow.trans (Real.exp_le_exp.mpr hx)
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  linarith

/-- **Task-Agnostic Concrete Numerical Non-Vacuity Witness for `CoupledEmpiricalBridgeContract`:**
for ANY probability measures `P, Q` on `X × Y`, ANY `[0, 1]`-valued measurable test battery of
size `≤ 10` containing a `{0, 1}`-valued loss `loss θ₀`, instantiating `heldoutIPMCoupledContract`
at split sizes `(m_train = 1400, m_heldout = 397)`, `16 / 397` held-out errors, and IPM threshold
`τ = 1 / 20` yields:
1. A non-vacuous coupled held-out + IPM deployment risk bound `≤ 1553 / 5000` (`31.06% < 9 / 10`)
   outside joint failure probability `1 / 10` via `CoupledEmpiricalBridgeContract.joint_failure_le`;
2. Simultaneous two-sample IPM risk transfer `|risk P - risk Q| ≤ 7 / 40` (`17.5%`) at confidence
   `19 / 20` on `1400` paired draws;
3. Explicit untestable IID-vs-mixture barrier at arbitrary split sizes `n_split`. -/
theorem coupled_heldout_ipm_numerical_witness
    {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure (X × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (tests : Finset ((X × Y) → ℝ)) (hcard : tests.card ≤ 10)
    (ht : ∀ t ∈ tests, Measurable t)
    (hb : ∀ t ∈ tests, ∀ z, t z ∈ Set.Icc (0 : ℝ) 1)
    (loss : Θ → (X × Y) → ℝ) {θ₀ : Θ} (hθ₀ : loss θ₀ ∈ tests)
    (h01 : ∀ z, loss θ₀ z = 0 ∨ loss θ₀ z = 1) :
    (((sampleLaw P 397).prod (twoSampleLaw P Q 397))
        {p | empRisk loss p.1 θ₀ ≤ (16 / 397 : ℝ) ∧
          Sampling.Accepts tests (ENNReal.ofReal (1 / 20)) p.2 ∧
          (1553 / 5000 : ℝ) < risk Q loss θ₀} ≤ ENNReal.ofReal (1 / 10)) ∧
    ((1553 / 5000 : ℝ) < (9 / 10 : ℝ)) ∧
    (ENNReal.ofReal (19 / 20) ≤
      twoSampleLaw P Q 1400
        {x | Sampling.Accepts tests (ENNReal.ofReal (1 / 20)) x →
          ∀ θ, loss θ ∈ tests → |risk P loss θ - risk Q loss θ| ≤ (7 / 40 : ℝ)}) ∧
    (∀ (n_split : ℕ) (laws : Set (Measure (X × Y))) (M : Measure (Measure (X × Y)))
        [IsProbabilityMeasure M] (S : BatchSampling X Y n_split),
        (∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ) →
        Sampling.MixtureOfIID M S →
        ∀ (φ : (Fin n_split → X × Y) → ℝ≥0∞), Measurable φ →
        ∀ (α : ℝ≥0∞),
          (∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ n_split) ≤ α) →
          (∫⁻ d, φ d ∂S) ≤ α) := by
  let certHeld : EmpiricalDatasetLocalizationCert (X × Y) Θ :=
    { refLaw := P
      deployLaw := Q
      refProb := inferInstance
      deployProb := inferInstance
      m_train := 1400
      m_heldout := 397
      tests := tests
      loss := loss
      ht := ht
      hb := hb
      τ := 1 / 20
      s := 1 / 10
      hτ := by norm_num
      hs := by norm_num }
  let certTrain : EmpiricalDatasetLocalizationCert (X × Y) Θ :=
    { certHeld with s := 1 / 16, hs := by norm_num }
  have hcard_enn : (tests.card : ℝ≥0∞) ≤ 10 := by exact_mod_cast hcard
  have htail_397 :
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2)) ≤
        ENNReal.ofReal (1 / 20) := by
    have h40 : 4 * (tests.card : ℝ≥0∞) ≤ ENNReal.ofReal 40 := by
      calc 4 * (tests.card : ℝ≥0∞) ≤ 4 * 10 := by gcongr
        _ = ENNReal.ofReal 40 := by norm_num
    have hexp : (40 : ℝ) * Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2) ≤ 1 / 20 := by
      have h7 : (7 : ℝ) ≤ 2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2 := by norm_num
      have heq : -2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2 = -(2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2) := by ring
      rw [heq]
      exact forty_mul_exp_neg_le_one_div_twenty h7
    calc 4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2))
        ≤ ENNReal.ofReal 40 * ENNReal.ofReal (Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal ((40 : ℝ) * Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2)) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (1 / 20) := ENNReal.ofReal_le_ofReal hexp
  have htail_1400 :
      4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2)) ≤
        ENNReal.ofReal (1 / 20) := by
    have h40 : 4 * (tests.card : ℝ≥0∞) ≤ ENNReal.ofReal 40 := by
      calc 4 * (tests.card : ℝ≥0∞) ≤ 4 * 10 := by gcongr
        _ = ENNReal.ofReal 40 := by norm_num
    have hexp : (40 : ℝ) * Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2) ≤ 1 / 20 := by
      have h7 : (7 : ℝ) ≤ 2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2 := by norm_num
      have heq : -2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2 = -(2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2) := by ring
      rw [heq]
      exact forty_mul_exp_neg_le_one_div_twenty h7
    calc 4 * (tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2))
        ≤ ENNReal.ofReal 40 * ENNReal.ofReal (Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal ((40 : ℝ) * Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2)) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (1 / 20) := ENNReal.ofReal_le_ofReal hexp
  have hcoup := coupled_heldout_binomial_and_ipm_transfer certHeld (n_held := 397) (m_ipm := 397)
    (k := 16) hθ₀ h01 (p_cert := 303 / 5000) (q := 16 / 397) (δ_held := 1 / 20)
    (by norm_num) (by norm_num) heldout_binomCdf_397_16_le
  have hsum_num : (303 / 5000 : ℝ) + 1 / 20 + 2 * (1 / 10) = 1553 / 5000 := by norm_num
  have htr_1400 := (empirical_dataset_ipm_soundness_and_transfer certTrain 1400).2
  have hgap_num : (1 / 20 : ℝ) + 2 * (1 / 16) = 7 / 40 := by norm_num
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · have hcoup' :
        ((sampleLaw P 397).prod (twoSampleLaw P Q 397))
          {p | empRisk loss p.1 θ₀ ≤ (16 / 397 : ℝ) ∧
            Sampling.Accepts tests (ENNReal.ofReal (1 / 20)) p.2 ∧
            (1553 / 5000 : ℝ) < risk Q loss θ₀} ≤
        ENNReal.ofReal (1 / 20) +
          4 * (tests.card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2)) := by
      simpa only [certHeld, hsum_num, Nat.cast_ofNat] using hcoup
    refine hcoup'.trans ?_
    calc ENNReal.ofReal (1 / 20) +
          4 * (tests.card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-2 * (397 : ℝ) * (1 / 10 : ℝ) ^ 2))
        ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) := add_le_add le_rfl htail_397
      _ = ENNReal.ofReal (1 / 10) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  · have h19 : ENNReal.ofReal (19 / 20) ≤
        1 - 4 * (tests.card : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2)) := by
      calc ENNReal.ofReal (19 / 20)
          = 1 - ENNReal.ofReal (1 / 20) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
            norm_num
        _ ≤ 1 - 4 * (tests.card : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-2 * (1400 : ℝ) * (1 / 16 : ℝ) ^ 2)) :=
            tsub_le_tsub_left htail_1400 1
    exact h19.trans (by simpa only [certTrain, certHeld, hgap_num, Nat.cast_ofNat] using htr_1400)
  · intro n_split laws M _ S hM hS φ hφ α hLevel
    exact empirical_dataset_iid_vs_mixture_untestable n_split hM hS hφ hLevel

end EmpiricalDatasetBridge

/-! ## Section 7: First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

section FamiliesAndDominance

/-- Canonical guarantee signature for high-probability empirical Bridge & held-out certificates. -/
def empiricalCertSignature : GuaranteeSignature where
  observable := .populationRisk
  operator := .valueBound
  quantifier := .highProb
  modality := .upper

/-- **Structure-Free Held-Out Fixed-Threshold `TheoremFamily`** on `Objects.BatchSetup`. -/
def heldoutCertificateFamily {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (θ : Θ) (k : ℕ) (p q δ : ℝ) (hp : 0 ≤ p) (hq : (n : ℝ) * q ≤ (k : ℝ))
    (hcdf : binomCdf n k p ≤ δ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := {s |
    IsProbabilityMeasure s.world.population ∧
    IsMarkovKernel s.world.task ∧
    Sampling.IID (dataLaw s) s.sampling ∧
    (∀ z, pointLossReal s θ z = 0 ∨ pointLossReal s θ z = 1) ∧
    Measurable (pointLossReal s θ)}
  conclusion := fun s =>
    s.sampling {S | realEmpRisk s S θ ≤ q ∧ p < realRisk s θ} ≤ ENNReal.ofReal δ
  family := .bridge
  signature := empiricalCertSignature
  proved := fun s ⟨hpop, hmk, hS, h01, hmeas⟩ => by
    have : IsProbabilityMeasure s.world.population := hpop
    have : IsMarkovKernel s.world.task := hmk
    exact heldout_certificate s hS h01 hmeas hp hq hcdf

/-- **Structure-Free Clopper–Pearson `TheoremFamily`** on `Objects.BatchSetup` (uniform over all
observed error counts without pre-committing to `(k, p, q)`). -/
def heldoutClopperPearsonFamily {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (θ : Θ) (δ : ℝ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := {s |
    IsProbabilityMeasure s.world.population ∧
    IsMarkovKernel s.world.task ∧
    Sampling.IID (dataLaw s) s.sampling ∧
    (∀ z, pointLossReal s θ z = 0 ∨ pointLossReal s θ z = 1) ∧
    Measurable (pointLossReal s θ)}
  conclusion := fun s =>
    s.sampling {S | binomCdf n (numErrors (pointLossReal s) S θ) (realRisk s θ) ≤ δ} ≤
      ENNReal.ofReal δ
  family := .bridge
  signature := empiricalCertSignature
  proved := fun s ⟨hpop, hmk, hS, h01, hmeas⟩ => by
    have : IsProbabilityMeasure s.world.population := hpop
    have : IsMarkovKernel s.world.task := hmk
    exact heldout_clopperPearson s hS h01 hmeas δ

/-- **Kernel-Checked `Dominates` Edge (`heldoutClopperPearson` ⪰ `heldoutCertificate`):**
on the identical structure-free IID `{0, 1}`-loss `BatchSetup` region, the count-uniform
Clopper–Pearson certificate strictly entails every fixed-threshold `heldout_certificate` bound via
`BinomialTail.mem_clopperPearson_event`. -/
theorem heldoutClopperPearson_dominates_fixedThreshold {n : ℕ} {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (θ : Θ) (k : ℕ) (p q δ : ℝ) (hp : 0 ≤ p) (hq : (n : ℝ) * q ≤ (k : ℝ))
    (hcdf : binomCdf n k p ≤ δ) :
    Dominates
      (heldoutClopperPearsonFamily (n := n) (X := X) (Y := Y) (O := O) (U := U) θ δ).toClaimSpec
      (heldoutCertificateFamily (n := n) (X := X) (Y := Y) (O := O) (U := U) θ k p q δ hp hq hcdf).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s hs hcp => ?_⟩
  rcases hs with ⟨hpop, hmk, _, h01, hmeas⟩
  have : IsProbabilityMeasure s.world.population := hpop
  have : IsMarkovKernel s.world.task := hmk
  have hprobData : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw World.dataLaw
    infer_instance
  refine (measure_mono ?_).trans hcp
  rintro S ⟨hemp, hrisk⟩
  have hk_real : (numErrors (pointLossReal s) S θ : ℝ) ≤ (k : ℝ) := by
    rw [numErrors_eq h01 S]
    exact (mul_le_mul_of_nonneg_left hemp (Nat.cast_nonneg n)).trans hq
  have hk : numErrors (pointLossReal s) S θ ≤ k := by exact_mod_cast hk_real
  exact mem_clopperPearson_event (D := dataLaw s) (ℓ := pointLossReal s) (h := θ)
    h01 hmeas hk hp hcdf hrisk

/-- **End-to-End Coupled Empirical Bridge `TheoremFamily`** (`n`-independent ridge transfer +
McDiarmid concentration on `(sampleLaw Q m_loc).prod s.sampling`). -/
def empiricalBridgeEndToEndFamily {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure 𝒬) (f : X → Y) (check : (X → Y) → 𝒬 → Prop) (R : Set (X → Y))
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) (B C wd b τ t η : ℝ)
    (hC : 0 < C) (hwd : 0 < wd) (ht : 0 ≤ t) (hη : 0 ≤ η) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := {s |
    (empiricalBridgeResidual (O := O) (Θ := Θ) (U := U) (n := n) Q f).holds s ∧
    LocalToGlobal s.world.population Q check R c ∧
    (∀ θ z, 0 ≤ pointLossReal s θ z ∧ pointLossReal s θ z ≤ B) ∧
    UniformReplaceOneStable A (pointLossReal s) (C / ((n : ℝ) * wd)) ∧
    (∀ g ∈ R, (hg : Measurable g) →
      ∫ S, risk (s.world.population ⊗ₘ Kernel.deterministic g hg) (pointLossReal s) (A S)
        ∂(sampleLaw (s.world.population ⊗ₘ Kernel.deterministic g hg) n) ≤ b)}
  conclusion := fun s =>
    ((sampleLaw Q m_loc).prod s.sampling)
        {p | Bridge.Accepts check f τ p.1 ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < realRisk s (A p.2)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) +
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2))
  family := .bridge
  signature := empiricalCertSignature
  proved := fun s ⟨hres, hL, hbound, hstab, hR⟩ =>
    empirical_bridge_end_to_end_guarantee hn s Q f hres hc hL hE A hC hwd ht hη hbound hstab hR

/-- **Naive Linear-in-`n` End-to-End Empirical Bridge `ClaimSpec`** (with transfer penalty
`B * (n + 1) * ε_hat.toReal` instead of `(B + C / wd) * ε_hat.toReal`). -/
def naiveEmpiricalBridgeEndToEndSpec {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure 𝒬) (f : X → Y) (check : (X → Y) → 𝒬 → Prop) (R : Set (X → Y))
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) (B C wd b τ t η : ℝ)
    (hC : 0 < C) (hwd : 0 < wd) (ht : 0 ≤ t) (hη : 0 ≤ η) :
    ClaimSpec (BatchSetup X Y O Θ U n) where
  region := (empiricalBridgeEndToEndFamily (O := O) (U := U) (m_loc := m_loc) hn Q f check R c hc hE
    A B C wd b τ t η hC hwd ht hη).region
  conclusion := fun s =>
    ((sampleLaw Q m_loc).prod s.sampling)
        {p | Bridge.Accepts check f τ p.1 ∧
          b + B * ((n : ℝ) + 1) * (c * ENNReal.ofReal (τ + t)).toReal + η < realRisk s (A p.2)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) +
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2))
  family := .bridge
  signature := empiricalCertSignature

/-- **Kernel-Checked `Dominates` Edge (`empiricalBridgeEndToEndFamily` ⪰ Naive Linear-in-`n` End-to-End):**
whenever `C / (B * wd) ≤ n` (`0 < B`, `0 < C`, `0 < wd`), the `n`-independent ridge stability
end-to-end guarantee has a tighter risk threshold and therefore strictly dominates the naive
linear-in-`n` dataset-TV end-to-end claim. -/
theorem empiricalBridgeEndToEnd_dominates_naiveTV {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (Q : Measure 𝒬) (f : X → Y) (check : (X → Y) → 𝒬 → Prop) (R : Set (X → Y))
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) (B C wd b τ t η : ℝ)
    (hB : 0 < B) (hC : 0 < C) (hwd : 0 < wd) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hregime : C / (B * wd) ≤ (n : ℝ)) :
    Dominates
      (empiricalBridgeEndToEndFamily (O := O) (U := U) (m_loc := m_loc) hn Q f check R c hc hE
        A B C wd b τ t η hC hwd ht hη).toClaimSpec
      (naiveEmpiricalBridgeEndToEndSpec (O := O) (U := U) (m_loc := m_loc) hn Q f check R c hc hE
        A B C wd b τ t η hC hwd ht hη) := by
  refine ⟨Set.Subset.rfl, fun s _ hstrong => ?_⟩
  have hBwd : 0 < B * wd := mul_pos hB hwd
  have hC_le : C ≤ (n : ℝ) * (B * wd) := (div_le_iff₀ hBwd).mp hregime
  have hdiv_le : C / wd ≤ B * (n : ℝ) := by
    rw [div_le_iff₀ hwd]
    linarith
  have hfac_le : B + C / wd ≤ B * ((n : ℝ) + 1) := by linarith
  have hmul_le :
      (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal ≤
        B * ((n : ℝ) + 1) * (c * ENNReal.ofReal (τ + t)).toReal :=
    mul_le_mul_of_nonneg_right hfac_le ENNReal.toReal_nonneg
  refine (measure_mono ?_).trans hstrong
  rintro ⟨qs, S⟩ ⟨hacc, hgt⟩
  exact ⟨hacc, by linarith⟩

/-- **Coupled Held-Out + Two-Sample IPM `TheoremFamily`** over `EmpiricalDatasetLocalizationCert`. -/
def coupledHeldoutIPMFamily {Z Θ : Type*} [MeasurableSpace Z]
    (n_held m_ipm k : ℕ) (θ₀ : Θ) (p_cert q δ_held : ℝ) :
    TheoremFamily (EmpiricalDatasetLocalizationCert Z Θ) where
  region := {cert |
    cert.loss θ₀ ∈ cert.tests ∧
    (∀ z, cert.loss θ₀ z = 0 ∨ cert.loss θ₀ z = 1) ∧
    0 ≤ p_cert ∧
    (n_held : ℝ) * q ≤ (k : ℝ) ∧
    binomCdf n_held k p_cert ≤ δ_held}
  conclusion := fun cert =>
    ((sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm))
        {p | empRisk cert.loss p.1 θ₀ ≤ q ∧
          Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) p.2 ∧
          p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀} ≤
      ENNReal.ofReal δ_held +
      4 * (cert.tests.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2))
  family := .bridge
  signature := empiricalCertSignature
  proved := fun cert ⟨hθ₀, h01, hp, hq, hcdf⟩ =>
    coupled_heldout_binomial_and_ipm_transfer cert hθ₀ h01 hp hq hcdf

end FamiliesAndDominance

end OpenTheory.Theorems.Bridge.EmpiricalCert
