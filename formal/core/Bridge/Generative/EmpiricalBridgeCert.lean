import Bridge.Generative.TrainedTransferBridge
import Bridge.Generative.GroupLawTester
import Bridge.Generative.Rules
import Bridge.Sampling
import Bridge.Tester
import Bridge.Transfer
import Bridge.Limits
import Foundations.Probability.BinomialTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic

/-! # End-to-End Empirical Bridge Certificates & Quantitative Tightness (`Bridge/Generative/EmpiricalBridgeCert.lean`)

Closes the empirical loop between OpenTheory's formal predictive theorems and actual perturbed or
real learning tasks on a **single coupled product probability space** (`μ_loc × μ_train`), while
proving sharp non-vacuity regime diagnostics and explicit residual-assumption boundaries:

1. **Finite-Space McDiarmid Concentration for Uniformly Stable Learners:**
   * `finite_mcdiarmid_hasSubgaussianMGF` & `finite_mcdiarmid_upper_tail`: exact bounded-difference
     sub-Gaussian MGF (`c = n * β² / 4`) and tail `exp (-2 * η² / (n * β²))` on finite `sampleLaw ρ n`.
   * `uniformLossStable_risk_concentration` & `ridge_stability_risk_concentration`: for ridge
     stability `β = C / (n * wd)`, realized population risk concentrates around its expectation with
     exponentially decaying tail `exp (-2 * n * wd² * η² / C²)`.
2. **Unified Coupled-Product-Space (`μ_loc × μ_train`) End-to-End Prediction Theorems:**
   * `ResidualAssumptions`: explicit record of untestable premises (IID query access, IID training
     access A1, label fidelity A4, zero held-out leakage A2).
   * `empirical_bridge_expected_risk_guarantee`: combines white-box stability (`β = C / (n * wd)`)
     with black-box `Bridge.locate` into an `n`-independent expected risk bound
     `E[risk(A S)] ≤ b + (B + C / wd) * ε_hat` outside `δ_loc`.
   * `empirical_bridge_coupled_union_bound` & `empirical_bridge_end_to_end_guarantee`: on the single
     coupled product space `(sampleLaw Q m_loc).prod s_emp.sampling`, certifies realized trained
     risk `s_emp.risk (A S) ≤ b + (B + C / wd) * ε_hat + η` with joint failure probability at most
     `exp (-2 * m_loc * t²) + exp (-2 * n * wd² * η² / C²)`.
3. **Quantitative Tightness & Non-Vacuity Diagnostics (Strict Separation vs. Naive Dataset-TV):**
   * `nonvacuous_regime_iff` & `naive_tv_vacuous_of_sample_size`: exact thresholds separating
     informative transferred bounds (`< τ_base`) from vacuous naive dataset-TV bounds (`≥ τ_base`).
   * `ridge_vs_naive_tv_strict_separation` & `ridge_vs_naive_tv_ratio_tendsto_atTop`: `n`-independent
     ridge stability transfer stays strictly non-vacuous uniformly in `n ≥ 1`, while naive dataset-TV
     diverges linearly to `+∞` as `n → ∞`.
4. **Concrete Certified Instance A — Perturbed Modular Addition (`p = 17`, `ε_pert = 2/289 ≤ 1/100`):**
   * `perturbedModAdd17`: explicit 2-entry corrupted `ZMod 17` addition table strictly outside
     `hypothesisClass 17` yet inside `Near (1/100) (hypothesisClass 17)`.
   * `perturbedModAdd17_end_to_end_cert` & `perturbedModAdd17_comm_sharp_end_to_end_cert`: full
     white-box + black-box + coupled McDiarmid stability certificates with explicit concrete
     constants (`p = 17, n = 10000, wd = 1, ε_hat = 1/100, δ_loc ≤ 1/20, δ_train ≤ 1/20`), proving
     the transferred risk bound `≤ 0.8008 < 16/17 < 1` is strictly non-vacuous while naive
     dataset-TV exceeds `200 > 1`.
5. **Concrete Certified Instance B — Real-Data Bridge Interface (`EmpiricalDatasetLocalizationCert`)
   & `digits-8x8` (`train = 1400, heldout = 397`):**
   * `EmpiricalDatasetLocalizationCert`, `coupled_heldout_binomial_and_ipm_transfer`, and
     `empirical_dataset_iid_vs_mixture_untestable` matching `docs/proposals/real-task-library.md`,
     `Bridge.Sampling.soundness`, `Foundations.Probability.BinomialTail.testSet_bound`, and
     `Bridge.Limits.mixtureOfIID_undetectable'`.
   * `digits8x8_bridge_cert_nonvacuous`: concrete non-vacuous instantiation at exact `digits-8x8`
     split sizes (`train = 1400, heldout = 397`, `16/397` held-out errors, Clopper–Pearson ceiling
     `303/5000 = 6.06%`, coupled IPM deployment ceiling `1553/5000 = 31.06% < 9/10` at 90% joint
     confidence, plus explicit untestable IID-vs-mixture barrier at `n = 1400` and `n = 397`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal NNReal

namespace OpenTheory.Bridge.Generative.EmpiricalBridgeCert

open OpenTheory.Assumptions
open OpenTheory.Probability
open OpenTheory.Bridge
open OpenTheory.Bridge.Sampling
open OpenTheory.Bridge.Limits
open OpenTheory.Bridge.Generative
open OpenTheory.Bridge.Generative.GroupLawTester
open OpenTheory.Bridge.Generative.TrainedTransferBridge
open OpenTheory.Generative.CoupledStabilityAndRobustness
open OpenTheory.Generative.ModArithPredictiveDynamics
open OpenTheory.Generative.ModArithDynamics
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.BinomialTail
open StatLean.StatisticalLearning

/-! ## Section 1: Finite-Space McDiarmid Concentration for Uniformly Stable Learners -/

section FiniteMcDiarmid

private lemma integrable_of_fintype_local {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x : α, |f x|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

private lemma measurableSingletonClass_fin_local {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] :
    MeasurableSingletonClass (Fin n → Z) := by
  refine ⟨fun S => ?_⟩
  have heq : ({S} : Set (Fin n → Z)) = Set.univ.pi (fun i => {S i}) := by
    ext T
    simp [Set.mem_pi, funext_iff]
  rw [heq]
  exact MeasurableSet.univ_pi fun i => measurableSet_singleton (S i)

private lemma integral_eq_sum_toReal_local {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    ∫ x, f x ∂μ = ∑ x : α, (μ {x}).toReal * f x := by
  rw [integral_fintype (integrable_of_fintype_local μ f)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, smul_eq_mul]

private lemma sum_singleton_toReal_eq_one_local {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, (μ {x}).toReal = 1 := by
  have h1 : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
  rw [integral_eq_sum_toReal_local] at h1
  simpa using h1

private lemma sampleLaw_singleton_toReal_local {n : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] (S : Fin n → Z) :
    (sampleLaw ρ n {S}).toReal = ∏ i : Fin n, (ρ {S i}).toReal := by
  have heq : ({S} : Set (Fin n → Z)) = Set.univ.pi (fun i => {S i}) := by
    ext T
    simp [Set.mem_pi, funext_iff]
  unfold sampleLaw
  rw [heq, Measure.pi_pi, ENNReal.toReal_prod]

private lemma integral_sampleLaw_eq_sum_local {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (g : (Fin n → Z) → ℝ) :
    ∫ S, g S ∂(sampleLaw ρ n) = ∑ S : Fin n → Z, (∏ i : Fin n, (ρ {S i}).toReal) * g S := by
  have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_local
  rw [integral_eq_sum_toReal_local]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sampleLaw_singleton_toReal_local]

private lemma integral_sampleLaw_succ_eq {n : ℕ} {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (h : (Fin (n + 1) → Z) → ℝ) :
    ∫ S, h S ∂(sampleLaw ρ (n + 1)) =
      ∫ S_rest, (∫ z, h (Fin.cons z S_rest) ∂ρ) ∂(sampleLaw ρ n) := by
  let e : (Z × (Fin n → Z)) ≃ (Fin (n + 1) → Z) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun S => (S 0, Fin.tail S)
      left_inv := fun p => by
        rcases p with ⟨z, S_rest⟩
        ext
        · simp
        · simp [Fin.tail_cons]
      right_inv := fun S => Fin.cons_self_tail S }
  rw [integral_sampleLaw_eq_sum_local, integral_sampleLaw_eq_sum_local]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun S_rest _ => ?_
  rw [integral_eq_sum_toReal_local, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma fin_cons_update_succ {n : ℕ} {Z : Type*} (z : Z) (S_rest : Fin n → Z)
    (j : Fin n) (z' : Z) :
    (Fin.cons z (Function.update S_rest j z') : Fin (n + 1) → Z) =
      Function.update (Fin.cons z S_rest : Fin (n + 1) → Z) j.succ z' := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · intro i
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      simp [Function.update_of_ne hij, Function.update_of_ne hne]

private lemma fin_cons_update_zero {n : ℕ} {Z : Type*} (z z' : Z) (S_rest : Fin n → Z) :
    (Fin.cons z' S_rest : Fin (n + 1) → Z) =
      Function.update (Fin.cons z S_rest : Fin (n + 1) → Z) 0 z' := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i
    simp

/-- **Finite-Space McDiarmid Sub-Gaussian MGF:** any function `f : (Fin n → Z) → ℝ` on a finite
probability space `(Z, ρ)` with replace-one bounded difference at most `β ≥ 0` has centered
sub-Gaussian MGF with sharp variance proxy `n * (β² / 4)` under `sampleLaw ρ n`. -/
theorem finite_mcdiarmid_hasSubgaussianMGF
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {β : ℝ} (hβ : 0 ≤ β) :
    ∀ (n : ℕ) (f : (Fin n → Z) → ℝ),
      (∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f S - f (Function.update S i z')| ≤ β) →
      HasSubgaussianMGF (fun S => f S - ∫ S', f S' ∂(sampleLaw ρ n))
        ⟨(n : ℝ) * (β ^ 2 / 4), mul_nonneg (Nat.cast_nonneg n) (by positivity)⟩
        (sampleLaw ρ n) := by
  intro n
  induction n with
  | zero =>
    intro f _
    have : MeasurableSingletonClass (Fin 0 → Z) := measurableSingletonClass_fin_local
    refine ⟨fun t => integrable_of_fintype_local _ _, fun t => ?_⟩
    unfold mgf
    have hconst : ∀ S : Fin 0 → Z, f S = f Fin.elim0 := fun S => by
      congr 1; funext i; exact i.elim0
    have hmean : ∫ S', f S' ∂(sampleLaw ρ 0) = f Fin.elim0 := by
      simp_rw [hconst]
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hzero : ∀ S : Fin 0 → Z, Real.exp (t * (f S - ∫ S', f S' ∂(sampleLaw ρ 0))) = 1 := by
      intro S
      rw [hconst S, hmean, sub_self, mul_zero, Real.exp_zero]
    simp_rw [hzero]
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    change (1 : ℝ) ≤ Real.exp (((0 : ℕ) : ℝ) * (β ^ 2 / 4) * t ^ 2 / 2)
    simp
  | succ n ih =>
    intro f hdiff
    have : MeasurableSingletonClass (Fin (n + 1) → Z) := measurableSingletonClass_fin_local
    have : MeasurableSingletonClass (Fin n → Z) := measurableSingletonClass_fin_local
    obtain ⟨z₀, _⟩ :=
      MeasureTheory.nonempty_of_measure_ne_zero (μ := ρ) (s := Set.univ)
        (by rw [measure_univ]; exact one_ne_zero)
    have hZ_nonempty : (Finset.univ : Finset Z).Nonempty := ⟨z₀, Finset.mem_univ z₀⟩
    let g : (Fin n → Z) → ℝ := fun S_rest => ∫ z, f (Fin.cons z S_rest) ∂ρ
    have hg_diff : ∀ (S_rest : Fin n → Z) (j : Fin n) (z' : Z),
        |g S_rest - g (Function.update S_rest j z')| ≤ β := by
      intro S_rest j z'
      dsimp only [g]
      rw [integral_eq_sum_toReal_local, integral_eq_sum_toReal_local, ← Finset.sum_sub_distrib]
      have hre :
          ∑ z : Z, ((ρ {z}).toReal * f (Fin.cons z S_rest) -
              (ρ {z}).toReal * f (Fin.cons z (Function.update S_rest j z'))) =
            ∑ z : Z, (ρ {z}).toReal *
              (f (Fin.cons z S_rest) - f (Function.update (Fin.cons z S_rest) j.succ z')) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [fin_cons_update_succ]
        ring
      rw [hre]
      calc |∑ z : Z, (ρ {z}).toReal *
              (f (Fin.cons z S_rest) - f (Function.update (Fin.cons z S_rest) j.succ z'))|
          ≤ ∑ z : Z, |(ρ {z}).toReal *
              (f (Fin.cons z S_rest) - f (Function.update (Fin.cons z S_rest) j.succ z'))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : Z, (ρ {z}).toReal * β := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hdiff (Fin.cons z S_rest) j.succ z')
              ENNReal.toReal_nonneg
        _ = β := by
            rw [← Finset.sum_mul, sum_singleton_toReal_eq_one_local ρ, one_mul]
    have hg_sub := ih g hg_diff
    have hmean_eq : ∫ S', f S' ∂(sampleLaw ρ (n + 1)) = ∫ S_rest, g S_rest ∂(sampleLaw ρ n) :=
      integral_sampleLaw_succ_eq ρ f
    refine ⟨fun t => integrable_of_fintype_local _ _, fun t => ?_⟩
    unfold mgf
    rw [integral_sampleLaw_succ_eq ρ]
    have hstep : ∀ S_rest : Fin n → Z,
        ∫ z, Real.exp (t * (f (Fin.cons z S_rest) - g S_rest)) ∂ρ ≤
          Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) := by
      intro S_rest
      let a : ℝ := Finset.univ.inf' hZ_nonempty (fun z => f (Fin.cons z S_rest))
      obtain ⟨z_min, _, hz_min⟩ := Finset.exists_mem_eq_inf' hZ_nonempty (fun z => f (Fin.cons z S_rest))
      have hmem : ∀ z : Z, f (Fin.cons z S_rest) ∈ Set.Icc a (a + β) := by
        intro z
        constructor
        · exact Finset.inf'_le (fun z' => f (Fin.cons z' S_rest)) (Finset.mem_univ z)
        · have hle : f (Fin.cons z S_rest) - f (Fin.cons z_min S_rest) ≤ β := by
            rw [fin_cons_update_zero z z_min S_rest]
            exact (le_abs_self _).trans (hdiff (Fin.cons z S_rest) 0 z_min)
          linarith [hz_min]
      have hsub_z := hasSubgaussianMGF_of_mem_Icc (μ := ρ) (a := a) (b := a + β)
        (X := fun z => f (Fin.cons z S_rest))
        (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall hmem)
      have hmgf_z := hsub_z.mgf_le t
      have hprox : (((‖(a + β) - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = β ^ 2 / 4 := by
        have hsub_eq : (a + β) - a = β := by ring
        rw [hsub_eq]
        push_cast
        rw [Real.norm_eq_abs, abs_of_nonneg hβ]
        ring
      rw [hprox] at hmgf_z
      exact hmgf_z
    have hfactor : ∀ S_rest : Fin n → Z,
        ∫ z, Real.exp (t * (f (Fin.cons z S_rest) - ∫ S', f S' ∂(sampleLaw ρ (n + 1)))) ∂ρ ≤
          Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) *
            Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) := by
      intro S_rest
      have hsplit : ∀ z : Z,
          Real.exp (t * (f (Fin.cons z S_rest) - ∫ S', f S' ∂(sampleLaw ρ (n + 1)))) =
            Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) *
              Real.exp (t * (f (Fin.cons z S_rest) - g S_rest)) := by
        intro z
        rw [hmean_eq, ← Real.exp_add]
        congr 1
        ring
      simp_rw [hsplit]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hstep S_rest) (Real.exp_pos _).le
    calc ∫ S_rest,
            (∫ z, Real.exp (t * (f (Fin.cons z S_rest) - ∫ S', f S' ∂(sampleLaw ρ (n + 1)))) ∂ρ)
            ∂(sampleLaw ρ n)
        ≤ ∫ S_rest,
            (Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) *
              Real.exp ((β ^ 2 / 4) * t ^ 2 / 2))
            ∂(sampleLaw ρ n) :=
          integral_mono (integrable_of_fintype_local _ _) (integrable_of_fintype_local _ _) hfactor
      _ = (∫ S_rest, Real.exp (t * (g S_rest - ∫ S', g S' ∂(sampleLaw ρ n))) ∂(sampleLaw ρ n)) *
            Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp (((n : ℝ) * (β ^ 2 / 4)) * t ^ 2 / 2) *
            Real.exp ((β ^ 2 / 4) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hg_sub.mgf_le t) (Real.exp_pos _).le
      _ = Real.exp ((((n + 1 : ℕ) : ℝ) * (β ^ 2 / 4)) * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Finite-Space McDiarmid Upper Tail:** for `n ≥ 1`, `β > 0`, and `η ≥ 0`, any function with
replace-one bounded difference at most `β` exceeds its mean by at least `η` with probability at
most `exp (-2 * η² / (n * β²))`. -/
theorem finite_mcdiarmid_upper_tail
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Z) → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (hdiff : ∀ (S : Fin n → Z) (i : Fin n) (z' : Z), |f S - f (Function.update S i z')| ≤ β) :
    sampleLaw ρ n {S | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} ≤
      ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
  have hsub := finite_mcdiarmid_hasSubgaussianMGF ρ hβ.le n f hdiff
  have htail := hsub.measure_ge_le hη
  have hset : {S : Fin n → Z | (∫ S', f S' ∂(sampleLaw ρ n)) + η ≤ f S} =
      {S : Fin n → Z | η ≤ f S - ∫ S', f S' ∂(sampleLaw ρ n)} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hexp : -η ^ 2 / (2 * ((n : ℝ) * (β ^ 2 / 4))) = -2 * η ^ 2 / ((n : ℝ) * β ^ 2) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hn_ne, hβ_ne]
    ring
  rw [hset]
  calc sampleLaw ρ n {S | η ≤ f S - ∫ S', f S' ∂(sampleLaw ρ n)}
      = ENNReal.ofReal ((sampleLaw ρ n).real {S | η ≤ f S - ∫ S', f S' ∂(sampleLaw ρ n)}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-η ^ 2 / (2 * ((n : ℝ) * (β ^ 2 / 4))))) :=
        ENNReal.ofReal_le_ofReal htail
    _ = ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
        rw [hexp]

/-- **Population-Risk Concentration for Uniformly Stable Learners:** if `A` is `β`-uniformly
loss-stable (`β > 0`), then the realized population risk `S ↦ risk ρ loss (A S)` satisfies exact
bounded differences `≤ β` and concentrates above its expectation with tail
`exp (-2 * η² / (n * β²))`. -/
theorem uniformLossStable_risk_concentration
    {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {β η : ℝ} (hβ : 0 < β) (hη : 0 ≤ η)
    (hstab : UniformLossStable A loss β) :
    sampleLaw ρ n {S | (∫ S', risk ρ loss (A S') ∂(sampleLaw ρ n)) + η ≤ risk ρ loss (A S)} ≤
      ENNReal.ofReal (Real.exp (-2 * η ^ 2 / ((n : ℝ) * β ^ 2))) := by
  refine finite_mcdiarmid_upper_tail ρ hn (fun S => risk ρ loss (A S)) hβ hη ?_
  intro S i z'
  unfold risk
  rw [integral_eq_sum_toReal_local, integral_eq_sum_toReal_local, ← Finset.sum_sub_distrib]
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
        rw [← Finset.sum_mul, sum_singleton_toReal_eq_one_local ρ, one_mul]

/-- **Ridge-Stability Exponential Concentration (`β = C / (n * wd)`):** when replace-one stability
scales as `C / (n * wd)`, the realized population risk exceeds its expectation by `η ≥ 0` with
probability at most `exp (-2 * n * wd² * η² / C²)` — decaying exponentially in sample size `n`. -/
theorem ridge_stability_risk_concentration
    {Z Θ : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {C wd η : ℝ}
    (hC : 0 < C) (hwd : 0 < wd) (hη : 0 ≤ η)
    (hstab : UniformLossStable A loss (C / ((n : ℝ) * wd))) :
    sampleLaw ρ n {S | (∫ S', risk ρ loss (A S') ∂(sampleLaw ρ n)) + η ≤ risk ρ loss (A S)} ≤
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < C / ((n : ℝ) * wd) := div_pos hC (mul_pos hn_pos hwd)
  have hconc := uniformLossStable_risk_concentration ρ hn A loss hβ_pos hη hstab
  have hexp :
      -2 * η ^ 2 / ((n : ℝ) * (C / ((n : ℝ) * wd)) ^ 2) =
        -2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hwd_ne : wd ≠ 0 := ne_of_gt hwd
    field_simp [hn_ne, hC_ne, hwd_ne]
  rwa [hexp] at hconc

end FiniteMcDiarmid

/-! ## Section 2: Residual Untestable Assumptions & Coupled Product Space (`μ_loc × μ_train`) End-to-End Theorems -/

section CoupledEndToEndBridge

/-- Explicit record of **residual untestable assumptions** carried by an empirical Bridge
certificate (matching `docs/proposals/real-task-library.md` and `AGENTS.md §Honesty Rule 8`).
None of these premises can be eliminated from finite data alone (see `Bridge.Limits`), so every
end-to-end empirical certificate surfaces them explicitly rather than burying them. -/
structure ResidualAssumptions {X Y O Θ U 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace 𝒬] {n : ℕ}
    (s_emp : Setting X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y) : Prop where
  /-- A1 (query side): the black-box tester draws IID queries from a probability law `Q`. -/
  queryAccessIID : IsProbabilityMeasure Q
  /-- A1 (training side): the training dataset is drawn IID from `s_emp.law`. -/
  trainAccessIID : Sampling.IID s_emp.law s_emp.sampling
  /-- A4 (label fidelity): the empirical task labels match the deterministic target `f`. -/
  labelFidelityA4 : Task.Deterministic s_emp.task f
  /-- Population normalization: the empirical input law is a probability measure. -/
  populationProb : IsProbabilityMeasure s_emp.population

private lemma measurableSet_accepts_local {A B 𝒬 : Type*} [MeasurableSpace 𝒬]
    {check : (A → B) → 𝒬 → Prop} {f : A → B} (hE : MeasurableSet {q | ¬ check f q})
    (τ : ℝ) (m : ℕ) :
    MeasurableSet {qs : Fin m → 𝒬 | Bridge.Accepts check f τ qs} := by
  have hcount : Measurable (fun qs : Fin m → 𝒬 => (violations check f qs : ℝ)) := by
    have heq : (fun qs : Fin m → 𝒬 => (violations check f qs : ℝ)) =
        fun qs => ∑ i : Fin m, ({q | ¬ check f q} : Set 𝒬).indicator (1 : 𝒬 → ℝ) (qs i) := by
      funext qs
      exact count_eq_sum_indicator {q | ¬ check f q} qs
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact (measurable_one.indicator hE).comp (measurable_pi_apply i)
  exact measurableSet_le hcount measurable_const

/-- **Step 1 + Step 2 Expected-Risk Empirical Bridge Guarantee:**
given an unknown empirical task `s_emp` satisfying explicit `ResidualAssumptions` (A1 IID access,
A4 label fidelity), if:
1. White-box verification certifies `[0, B]`-bounded loss and `C / (n * wd)`-uniform stability
   (`ε = 0, δ = 0`);
2. Black-box testing with `LocalToGlobal s_emp.population Q check R c` (`c ≠ ⊤`) runs `m_loc` IID
   queries from `Q` with threshold `τ` and slack `t ≥ 0`;
3. Every exact target `g ∈ R` has expected trained risk at most `b`;
then accepting while the unknown task's expected trained risk exceeds the `n`-independent ceiling
`b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal` has probability at most
`exp (-2 * m_loc * t²)`. -/
theorem empirical_bridge_expected_risk_guarantee
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (s_emp : Setting X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hres : ResidualAssumptions s_emp Q f)
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : LocalToGlobal s_emp.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t : ℝ}
    (hC : 0 ≤ C) (hwd : 0 < wd) (ht : 0 ≤ t)
    (hbound : ∀ θ z, 0 ≤ s_emp.pointLoss θ z ∧ s_emp.pointLoss θ z ≤ B)
    (hstab : UniformLossStable A s_emp.pointLoss (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (A S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) n) ≤ b) :
    sampleLaw Q m_loc
        {qs | Bridge.Accepts check f τ qs ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal <
            ∫ S, s_emp.risk (A S) ∂s_emp.sampling} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) := by
  have : IsProbabilityMeasure Q := hres.queryAccessIID
  have : IsProbabilityMeasure s_emp.population := hres.populationProb
  refine (measure_mono ?_).trans (locate (τ := τ) hL hE ht m_loc)
  rintro qs ⟨hacc, hbad⟩
  refine ⟨hacc, ?_⟩
  by_contra hle
  have hdist : distToSet s_emp.population f R ≤ c * ENNReal.ofReal (τ + t) := not_lt.mp hle
  have hnear : s_emp ∈ (Near (c * ENNReal.ofReal (τ + t)) R : Region X Y O Θ U n) :=
    ⟨f, hres.labelFidelityA4, hdist⟩
  have hε_ne : c * ENNReal.ofReal (τ + t) ≠ ⊤ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
  have htr := bridge_trained_learner_near_region_transfer s_emp hres.trainAccessIID hε_ne hnear
    A hbound hstab hβ_nn hR
  have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hwd_ne : wd ≠ 0 := ne_of_gt hwd
    field_simp [hn_ne, hwd_ne]
  rw [hcancel] at htr
  linarith

/-- **Generic Coupled Product-Space Union Bound (`μ_loc × μ_train`):**
for ANY training-sample deviation certificate `δ_train` bounding the event that realized risk
`s_emp.risk (A S)` exceeds its expectation by `η`, combining Step 1 (white-box ridge stability),
Step 2 (black-box Bridge localization), and Step 3 on the single product probability space
`(sampleLaw Q m_loc).prod s_emp.sampling` gives joint failure probability at most
`exp (-2 * m_loc * t²) + δ_train`. -/
theorem empirical_bridge_coupled_union_bound
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (s_emp : Setting X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hres : ResidualAssumptions s_emp Q f)
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : LocalToGlobal s_emp.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t η : ℝ} {δ_train : ℝ≥0∞}
    (hC : 0 ≤ C) (hwd : 0 < wd) (ht : 0 ≤ t)
    (hbound : ∀ θ z, 0 ≤ s_emp.pointLoss θ z ∧ s_emp.pointLoss θ z ≤ B)
    (hstab : UniformLossStable A s_emp.pointLoss (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (A S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) n) ≤ b)
    (htrain : s_emp.sampling {S | (∫ S', s_emp.risk (A S') ∂s_emp.sampling) + η < s_emp.risk (A S)} ≤
      δ_train) :
    ((sampleLaw Q m_loc).prod s_emp.sampling)
        {p | Bridge.Accepts check f τ p.1 ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < s_emp.risk (A p.2)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) + δ_train := by
  have : IsProbabilityMeasure Q := hres.queryAccessIID
  have : IsProbabilityMeasure s_emp.population := hres.populationProb
  have : IsProbabilityMeasure s_emp.law := by
    have htask_eq : s_emp.task = Kernel.deterministic f (measurable_of_countable f) := by
      ext x u
      rw [hres.labelFidelityA4 x, Kernel.deterministic_apply]
    unfold Setting.law
    rw [htask_eq]
    unfold dataLaw
    infer_instance
  have : IsProbabilityMeasure s_emp.sampling := by
    rw [hres.trainAccessIID]
    infer_instance
  have : MeasurableSingletonClass (Fin n → X × Y) := measurableSingletonClass_fin_local
  by_cases hfar : c * ENNReal.ofReal (τ + t) < distToSet s_emp.population f R
  · let E_loc : Set (Fin m_loc → 𝒬) := {qs | Bridge.Accepts check f τ qs}
    have hE_loc : MeasurableSet E_loc := measurableSet_accepts_local hE τ m_loc
    have hsub :
        {p : (Fin m_loc → 𝒬) × (Fin n → X × Y) |
          Bridge.Accepts check f τ p.1 ∧
            b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < s_emp.risk (A p.2)} ⊆
          Prod.fst ⁻¹' E_loc := fun p hp => hp.1
    have hloc_bound : sampleLaw Q m_loc E_loc ≤ ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) := by
      have h := locate (τ := τ) hL hE ht m_loc
      simpa [E_loc, hfar] using h
    calc ((sampleLaw Q m_loc).prod s_emp.sampling) _
        ≤ ((sampleLaw Q m_loc).prod s_emp.sampling) (Prod.fst ⁻¹' E_loc) := measure_mono hsub
      _ = sampleLaw Q m_loc E_loc :=
          measurePreserving_fst.measure_preimage hE_loc.nullMeasurableSet
      _ ≤ ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) := hloc_bound
      _ ≤ ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) + δ_train := le_self_add
  · have hdist : distToSet s_emp.population f R ≤ c * ENNReal.ofReal (τ + t) := not_lt.mp hfar
    have hnear : s_emp ∈ (Near (c * ENNReal.ofReal (τ + t)) R : Region X Y O Θ U n) :=
      ⟨f, hres.labelFidelityA4, hdist⟩
    have hε_ne : c * ENNReal.ofReal (τ + t) ≠ ⊤ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
    have htr := bridge_trained_learner_near_region_transfer s_emp hres.trainAccessIID hε_ne hnear
      A hbound hstab hβ_nn hR
    have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hwd_ne : wd ≠ 0 := ne_of_gt hwd
      field_simp [hn_ne, hwd_ne]
    rw [hcancel] at htr
    let E_tr : Set (Fin n → X × Y) :=
      {S | (∫ S', s_emp.risk (A S') ∂s_emp.sampling) + η < s_emp.risk (A S)}
    have hE_tr : MeasurableSet E_tr := (Set.toFinite E_tr).measurableSet
    have hsub :
        {p : (Fin m_loc → 𝒬) × (Fin n → X × Y) |
          Bridge.Accepts check f τ p.1 ∧
            b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < s_emp.risk (A p.2)} ⊆
          Prod.snd ⁻¹' E_tr := by
      rintro ⟨qs, S⟩ ⟨_, hbad⟩
      change (∫ S', s_emp.risk (A S') ∂s_emp.sampling) + η < s_emp.risk (A S)
      linarith
    calc ((sampleLaw Q m_loc).prod s_emp.sampling) _
        ≤ ((sampleLaw Q m_loc).prod s_emp.sampling) (Prod.snd ⁻¹' E_tr) := measure_mono hsub
      _ = s_emp.sampling E_tr :=
          measurePreserving_snd.measure_preimage hE_tr.nullMeasurableSet
      _ ≤ δ_train := htrain
      _ ≤ ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) + δ_train := le_add_self

/-- **Unified End-to-End Empirical Prediction Theorem (`empirical_bridge_end_to_end_guarantee`):**
on the **single coupled product probability space `(sampleLaw Q m_loc).prod s_emp.sampling`** of
black-box localization queries and IID training samples for an UNKNOWN empirical task `s_emp`:
- **Step 1 (White-box, `ε = 0, δ = 0`):** verifies `[0, B]`-bounded loss and `C / (n * wd)`-uniform
  algorithmic stability (`0 < C`, `0 < wd`, `1 ≤ n`);
- **Step 2 (Black-box localization on `m_loc` queries):** certifies `s_emp ∈ Near_{ε_hat}(R)` with
  `ε_hat = c * ENNReal.ofReal (τ + t)` outside probability `δ_loc = exp (-2 * m_loc * t²)`;
- **Step 3 (Coupled trained-learner transfer + McDiarmid stability concentration):** lifts any
  formal-region expected risk ceiling `b` on `R` to a **high-probability guarantee on the realized
  trained model `A S`** on the unknown empirical task `s_emp`:
  `s_emp.risk (A S) ≤ b + (B + C / wd) * ε_hat.toReal + η`
  except on a joint bad event of probability at most
  `exp (-2 * m_loc * t²) + exp (-2 * n * wd² * η² / C²)`,
while explicitly carrying `ResidualAssumptions s_emp Q f` (A1 IID access, A4 label fidelity). -/
theorem empirical_bridge_end_to_end_guarantee
    {n m_loc : ℕ} (hn : 1 ≤ n)
    {X Y O Θ U 𝒬 : Type*}
    [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace 𝒬]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (s_emp : Setting X Y O Θ U n) (Q : Measure 𝒬) (f : X → Y)
    (hres : ResidualAssumptions s_emp Q f)
    {check : (X → Y) → 𝒬 → Prop} {R : Set (X → Y)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : LocalToGlobal s_emp.population Q check R c)
    (hE : MeasurableSet {q | ¬ check f q})
    (A : (Fin n → X × Y) → Θ) {B C wd b τ t η : ℝ}
    (hC : 0 < C) (hwd : 0 < wd) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hbound : ∀ θ z, 0 ≤ s_emp.pointLoss θ z ∧ s_emp.pointLoss θ z ≤ B)
    (hstab : UniformLossStable A s_emp.pointLoss (C / ((n : ℝ) * wd)))
    (hR : ∀ g ∈ R,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (A S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) n) ≤ b) :
    ((sampleLaw Q m_loc).prod s_emp.sampling)
        {p | Bridge.Accepts check f τ p.1 ∧
          b + (B + C / wd) * (c * ENNReal.ofReal (τ + t)).toReal + η < s_emp.risk (A p.2)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m_loc : ℝ) * t ^ 2)) +
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * wd ^ 2 * η ^ 2 / C ^ 2)) := by
  have : IsProbabilityMeasure s_emp.population := hres.populationProb
  have : IsProbabilityMeasure s_emp.law := by
    have htask_eq : s_emp.task = Kernel.deterministic f (measurable_of_countable f) := by
      ext x u
      rw [hres.labelFidelityA4 x, Kernel.deterministic_apply]
    unfold Setting.law
    rw [htask_eq]
    unfold dataLaw
    infer_instance
  refine empirical_bridge_coupled_union_bound hn s_emp Q f hres hc hL hE A hC.le hwd ht
    hbound hstab hR ?_
  rw [hres.trainAccessIID]
  refine (measure_mono ?_).trans
    (ridge_stability_risk_concentration s_emp.law hn A s_emp.pointLoss hC hwd hη hstab)
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  exact le_of_lt hS

end CoupledEndToEndBridge

/-! ## Section 3: Quantitative Tightness & Non-Vacuity Diagnostic Lemmas -/

section TightnessDiagnostics

/-- **Exact Non-Vacuity Regime Threshold:**
for a positive transfer factor `B + C / wd > 0` and any baseline ceiling `τ_base` (e.g., `1` or
chance error `1 - 1 / K`), the `n`-independent ridge stability transferred bound
`b + (B + C / wd) * ε` is strictly informative (`< τ_base`) if and only if
`ε < (τ_base - b) / (B + C / wd)`. -/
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
3. As `n → ∞`, the naive dataset-TV transferred bound diverges to `+∞`
   (`Tendsto → atTop`) and is eventually vacuous (`≥ τ_base`). -/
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

/-! ## Section 4: Concrete Certified Instance A — Perturbed Modular Addition (`p = 17`, `ε_pert ≤ 1/100`) -/

section ConcreteModAdd17

/-- Unit-normalized Fourier feature map `Φ_unit(x) = (1 / √p) * fourierFeatureMap π x`, satisfying
exact dimension-free norm squared `∑ j, (Φ_unit x j)² = 1` for every `p ≥ 1`. -/
def unitFourierFeatureMap {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) (j : Fin (2 * p)) : ℝ :=
  (1 / Real.sqrt (p : ℝ)) * fourierFeatureMap π x j

theorem unitFourierFeatureMap_normSq {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (x : ZMod p × ZMod p) :
    ∑ j : Fin (2 * p), (unitFourierFeatureMap π x j) ^ 2 = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hpt : ∀ j : Fin (2 * p),
      (unitFourierFeatureMap π x j) ^ 2 = (1 / (p : ℝ)) * (fourierFeatureMap π x j) ^ 2 := by
    intro j
    unfold unitFourierFeatureMap
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hp_pos.le]
  simp_rw [hpt, ← Finset.mul_sum, fourierFeatureMap_normSq π x]
  field_simp [ne_of_gt hp_pos]

/-- **First-Principles Expected-Risk Upper Bound for Empirical Ridge:**
for ANY feature map `Φ` with `‖Φ(x)‖² ≤ R_sq`, one-hot label encoding (`B_y = 1`), weight decay
`wd > 0`, and ANY probability law `ρ` on `X × Y`, optimality of `empRidgeMinimizer` relative to
`W = 0` (`empRisk ≤ 1 / 2`) combined with Bousquet–Elisseeff stability (`uniformStability_expected_genGap_le`)
proves `E_{S ~ ρ^⊗n}[risk_ρ (empRidgeMinimizer S)] ≤ 1 / 2 + (2 * R_sq * (1 + √R_sq / √wd)²) / (n * wd)`. -/
theorem empRidgeMinimizer_expected_risk_le_half_add_stability
    {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n)
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Φ : X → J → ℝ) {wd R_sq : ℝ} (hwd : 0 < wd) (hR : 0 ≤ R_sq)
    (hΦ : ∀ x : X, ∑ j : J, (Φ x j) ^ 2 ≤ R_sq) :
    ∫ S, risk ρ (ridgeSqLoss Φ oneHotLabelEnc) (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S)
        ∂(sampleLaw ρ n) ≤
      (1 / 2 : ℝ) +
        (2 * R_sq * (1 + Real.sqrt R_sq / Real.sqrt wd) ^ 2) / ((n : ℝ) * wd) := by
  have : MeasurableSingletonClass (Fin n → X × Y) := measurableSingletonClass_fin_local
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have henc_eq : ∀ y : Y, ∑ c : Y, (oneHotLabelEnc y c) ^ 2 = 1 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : Y, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
      intro c; split_ifs <;> norm_num
    simp_rw [hpt]
    simp
  have hemp_le : ∀ S : Fin n → X × Y,
      empRisk (ridgeSqLoss Φ oneHotLabelEnc) S (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) ≤
        1 / 2 := by
    intro S
    let S_enc : Fin n → X × (Y → ℝ) := fun i => ((S i).1, oneHotLabelEnc (S i).2)
    let W_S : Y → J → ℝ := empRidgeMinimizer hn Φ oneHotLabelEnc hwd S
    have hquad := empRidgeLoss_exact_quadratic_identity Φ wd S_enc W_S (fun _ _ => 0)
    have hgrad0 : frobInner (empRidgeGrad Φ wd S_enc W_S) (fun c j => (0 : ℝ) - W_S c j) = 0 := by
      unfold frobInner
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
      rw [empRidgeMinimizer_grad_eq_zero hn Φ oneHotLabelEnc hwd S c j, zero_mul]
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
  -- Uniform replace-one stability on the ridge norm ball matches `bridge_empRidge_sqLoss_n_independent_transfer`
  set R : ℝ := Real.sqrt R_sq
  set M_err : ℝ := 1 + R / Real.sqrt wd
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
  have hres_le : ∀ (S : Fin n → X × Y) (z : X × Y),
      Real.sqrt (∑ c : Y, (spectralPred Φ (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) z.1 c -
        oneHotLabelEnc z.2 c) ^ 2) ≤ M_err := by
    intro S z
    have hW_norm := empRidgeMinimizer_frobNormSq_le hn Φ oneHotLabelEnc hwd (B_y := 1)
      (by norm_num) (fun y => by rw [henc_eq y]; norm_num) S
    have hpred_sq :
        ∑ c : Y, (spectralPred Φ (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2 ≤
          (R / Real.sqrt wd) ^ 2 := by
      calc ∑ c : Y, (spectralPred Φ (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2
          ≤ R_sq * frobNormSq (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) :=
            spectralPred_sq_sum_le Φ _ z.1 (hΦ z.1)
        _ ≤ R_sq * (1 ^ 2 / wd) := mul_le_mul_of_nonneg_left hW_norm hR
        _ = (R / Real.sqrt wd) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hR, Real.sq_sqrt hwd.le, one_pow]
            ring
    have hpred_norm :
        Real.sqrt (∑ c : Y, (spectralPred Φ (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2) ≤
          R / Real.sqrt wd := by
      calc Real.sqrt _
          ≤ Real.sqrt ((R / Real.sqrt wd) ^ 2) := Real.sqrt_le_sqrt hpred_sq
        _ = R / Real.sqrt wd := Real.sqrt_sq (by positivity)
    have htri : ∀ (u v : Y → ℝ),
        Real.sqrt (∑ c : Y, (u c - v c) ^ 2) ≤
          Real.sqrt (∑ c : Y, (u c) ^ 2) + Real.sqrt (∑ c : Y, (v c) ^ 2) := by
      intro u v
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
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) u v
      have habs : |∑ c : Y, u c * v c| ≤
          Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2) := by
        have hsq : |∑ c : Y, u c * v c| ^ 2 ≤
            (Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2)) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]; exact hcs
        nlinarith [abs_nonneg (∑ c : Y, u c * v c),
          mul_nonneg (Real.sqrt_nonneg (∑ c : Y, (u c) ^ 2)) (Real.sqrt_nonneg (∑ c : Y, (v c) ^ 2))]
      linarith [neg_le_abs (∑ c : Y, u c * v c)]
    calc Real.sqrt (∑ c : Y, (spectralPred Φ (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) z.1 c -
            oneHotLabelEnc z.2 c) ^ 2)
        ≤ Real.sqrt (∑ c : Y, (spectralPred Φ (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S) z.1 c) ^ 2) +
          Real.sqrt (∑ c : Y, (oneHotLabelEnc z.2 c) ^ 2) := htri _ _
      _ ≤ R / Real.sqrt wd + 1 := by
          rw [henc_eq z.2, Real.sqrt_one]
          linarith
      _ = M_err := by dsimp only [M_err]; ring
  have hstab : UniformLossStable (empRidgeMinimizer hn Φ (oneHotLabelEnc (Y := Y)) hwd)
      (ridgeSqLoss Φ (oneHotLabelEnc (Y := Y))) ((2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd)) := by
    intro S i₀ z' z
    let W := empRidgeMinimizer hn Φ oneHotLabelEnc hwd S
    let W' := empRidgeMinimizer hn Φ oneHotLabelEnc hwd (Function.update S i₀ z')
    let r : Y → ℝ := fun c => spectralPred Φ W z.1 c - oneHotLabelEnc z.2 c
    let r' : Y → ℝ := fun c => spectralPred Φ W' z.1 c - oneHotLabelEnc z.2 c
    have hdiff_eq : ridgeSqLoss Φ oneHotLabelEnc W z - ridgeSqLoss Φ oneHotLabelEnc W' z =
        (1 / 2 : ℝ) * ∑ c : Y, (r c + r' c) * (r c - r' c) := by
      dsimp only [ridgeSqLoss, r, r']
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => by ring
    have hcs : ∀ (u v : Y → ℝ), |∑ c : Y, u c * v c| ≤
        Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2) := by
      intro u v
      have hu : 0 ≤ ∑ c : Y, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv : 0 ≤ ∑ c : Y, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : |∑ c : Y, u c * v c| ^ 2 ≤
          (Real.sqrt (∑ c : Y, (u c) ^ 2) * Real.sqrt (∑ c : Y, (v c) ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
        exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) u v
      nlinarith [abs_nonneg (∑ c : Y, u c * v c),
        mul_nonneg (Real.sqrt_nonneg (∑ c : Y, (u c) ^ 2)) (Real.sqrt_nonneg (∑ c : Y, (v c) ^ 2))]
    have hadd_norm : Real.sqrt (∑ c : Y, (r c + r' c) ^ 2) ≤ 2 * M_err := by
      have hu : 0 ≤ ∑ c : Y, (r c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv : 0 ≤ ∑ c : Y, (r' c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn : 0 ≤ Real.sqrt (∑ c : Y, (r c) ^ 2) + Real.sqrt (∑ c : Y, (r' c) ^ 2) := by positivity
      have htri : Real.sqrt (∑ c : Y, (r c + r' c) ^ 2) ≤
          Real.sqrt (∑ c : Y, (r c) ^ 2) + Real.sqrt (∑ c : Y, (r' c) ^ 2) := by
        rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_le_sqrt ?_
        have hexp : ∑ c : Y, (r c + r' c) ^ 2 =
            (∑ c : Y, (r c) ^ 2) + 2 * (∑ c : Y, r c * r' c) + (∑ c : Y, (r' c) ^ 2) := by
          have hpt : ∀ c : Y, (r c + r' c) ^ 2 = (r c) ^ 2 + 2 * (r c * r' c) + (r' c) ^ 2 :=
            fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith [(le_abs_self _).trans (hcs r r')]
      linarith [hres_le S z, hres_le (Function.update S i₀ z') z]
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
      have hfrob := empRidgeMinimizer_replaceOne_frob_le hn Φ oneHotLabelEnc hwd hR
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
          mul_le_mul_of_nonneg_left (hcs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((2 * M_err) * (R * ((2 * R * M_err) / ((n : ℝ) * wd)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hadd_norm hsub_norm (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
      _ = (2 * (R * R) * M_err ^ 2) / ((n : ℝ) * wd) := by ring
      _ = (2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd) := by rw [Real.mul_self_sqrt hR]
  have hgen := uniformStability_expected_genGap_le hn ρ
    (empRidgeMinimizer hn Φ oneHotLabelEnc hwd) (ridgeSqLoss Φ oneHotLabelEnc) hstab
  have hgap :
      (∫ S, risk ρ (ridgeSqLoss Φ oneHotLabelEnc) (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S)
          ∂(sampleLaw ρ n)) -
      (∫ S, empRisk (ridgeSqLoss Φ oneHotLabelEnc) S (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S)
          ∂(sampleLaw ρ n)) ≤ (2 * R_sq * M_err ^ 2) / ((n : ℝ) * wd) := by
    rw [← integral_sub (integrable_of_fintype_local _ _) (integrable_of_fintype_local _ _)]
    exact (le_abs_self _).trans hgen
  have hemp_int :
      ∫ S, empRisk (ridgeSqLoss Φ oneHotLabelEnc) S (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S)
          ∂(sampleLaw ρ n) ≤ 1 / 2 := by
    calc ∫ S, empRisk (ridgeSqLoss Φ oneHotLabelEnc) S (empRidgeMinimizer hn Φ oneHotLabelEnc hwd S)
            ∂(sampleLaw ρ n)
        ≤ ∫ _S, (1 / 2 : ℝ) ∂(sampleLaw ρ n) :=
          integral_mono (integrable_of_fintype_local _ _) (integrable_of_fintype_local _ _) hemp_le
      _ = 1 / 2 := by
          rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  linarith

/-- Concrete perturbed modular addition table on `ZMod 17`: corrupts exactly `2` of the `289`
entries (`(0, 0)` and `(1, 1)`), so `taskDist = 2 / 289 < 1 / 100` while breaking left cancellation
so the task lies strictly outside `hypothesisClass 17`. -/
def perturbedModAdd17 (x : ZMod 17 × ZMod 17) : ZMod 17 :=
  if x = (0, 0) ∨ x = (1, 1) then x.1 + x.2 + 1 else x.1 + x.2

/-- `perturbedModAdd17` lies strictly outside `hypothesisClass 17` (it fails left cancellation at
`a = 0, b = 0, c = 1`). -/
theorem perturbedModAdd17_not_mem_hypothesisClass :
    perturbedModAdd17 ∉ hypothesisClass 17 := by
  intro hmem
  have hchk := relabelGroupCheck_of_mem_hypothesisClass hmem ((0 : ZMod 17), (0 : ZMod 17), (1 : ZMod 17))
  have hlc : perturbedModAdd17 (0, 0) = perturbedModAdd17 (0, 1) → (0 : ZMod 17) = 1 := hchk.2.2
  have heq : perturbedModAdd17 (0, 0) = perturbedModAdd17 (0, 1) := by decide
  exact (by decide : (0 : ZMod 17) ≠ 1) (hlc heq)

/-- `perturbedModAdd17` lies in `symmetricClass 17` (both corrupted entries lie on the diagonal)
and within `2 / 289 ≤ 1 / 100` of `hypothesisClass 17` under the uniform population. -/
theorem perturbedModAdd17_distToSet_le :
    perturbedModAdd17 ∈ symmetricClass 17 ∧
    distToSet (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
      perturbedModAdd17 (hypothesisClass 17) ≤ ENNReal.ofReal (1 / 100) := by
  constructor
  · intro a b
    unfold perturbedModAdd17
    have hsym : ((a, b) = ((0 : ZMod 17), 0) ∨ (a, b) = (1, 1)) ↔
        ((b, a) = ((0 : ZMod 17), 0) ∨ (b, a) = (1, 1)) := by
      simp [Prod.ext_iff, and_comm]
    by_cases h : (a, b) = (0, 0) ∨ (a, b) = (1, 1)
    · have h' : (b, a) = (0, 0) ∨ (b, a) = (1, 1) := hsym.mp h
      simp only [h, h', ↓reduceIte]
      ring
    · have h' : ¬ ((b, a) = (0, 0) ∨ (b, a) = (1, 1)) := fun hc => h (hsym.mpr hc)
      simp only [h, h', ↓reduceIte]
      ring
  · have hmem : relabelTarget (Equiv.refl (ZMod 17)) ∈ hypothesisClass 17 :=
      ⟨Equiv.refl (ZMod 17), rfl⟩
    refine (distToSet_le hmem).trans ?_
    rw [taskDist_uniformOn]
    have hfilt : (Finset.univ.filter fun x : ZMod 17 × ZMod 17 =>
        perturbedModAdd17 x ≠ relabelTarget (Equiv.refl (ZMod 17)) x) =
        {((0 : ZMod 17), (0 : ZMod 17)), ((1 : ZMod 17), (1 : ZMod 17))} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and]
      unfold perturbedModAdd17 relabelTarget
      simp only [Equiv.refl_symm, Equiv.refl_apply]
      by_cases hx : x = (0, 0) ∨ x = (1, 1)
      · simp only [hx, ↓reduceIte, iff_true]
        intro hEq
        have h1 : (1 : ZMod 17) = 0 := by
          have := congrArg (fun z : ZMod 17 => z - (x.1 + x.2)) hEq
          simpa using this
        exact (by decide : (1 : ZMod 17) ≠ 0) h1
      · simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false]
    have hcard : #(Finset.univ.filter fun x : ZMod 17 × ZMod 17 =>
        perturbedModAdd17 x ≠ relabelTarget (Equiv.refl (ZMod 17)) x) = 2 := by
      rw [hfilt, Finset.card_pair]
      decide
    have htot : Fintype.card (ZMod 17 × ZMod 17) = 289 := by
      rw [Fintype.card_prod, ZMod.card]
    rw [hcard, htot]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Concrete ridge norm-ball parameter space `{W : ZMod 17 → Fin 34 → ℝ // frobNormSq W ≤ 1}` for
`p = 17, wd = 1, B_y = 1`. -/
abbrev RidgeBall17 := {W : ZMod 17 → Fin (2 * 17) → ℝ // frobNormSq W ≤ 1}

/-- Concrete empirical `Setting` for `p = 17` perturbed modular addition with `n = 10000` IID
training samples, normalized Fourier features `unitFourierFeatureMap π`, and squared loss on the
white-box certified ridge norm ball `RidgeBall17`. -/
def perturbedModAdd17Setting (π : Equiv.Perm (ZMod 17))
    (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    Setting (ZMod 17 × ZMod 17) (ZMod 17) (ZMod 17 → ℝ) RidgeBall17 Unit 10000 where
  population := uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))
  task := Kernel.deterministic f_emp (measurable_of_countable f_emp)
  sampling := sampleLaw
    (dataLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
      (Kernel.deterministic f_emp (measurable_of_countable f_emp))) 10000
  model := fun W x => spectralPred (unitFourierFeatureMap π) W.1 x
  algorithm :=
    { init := Measure.dirac ()
      step := fun _ _ _ => Measure.dirac ()
      params := fun _ => ⟨fun _ _ => 0, by unfold frobNormSq; simp⟩ }
  loss := fun o y => (1 / 2 : ℝ) * ∑ c : ZMod 17, (o c - oneHotLabelEnc y c) ^ 2

/-- Concrete white-box empirical ridge learner mapping any `10000`-sample dataset on `ZMod 17` into
the certified norm ball `RidgeBall17` (`wd = 1`). -/
def ridgeLearner17 (π : Equiv.Perm (ZMod 17)) :
    (Fin 10000 → (ZMod 17 × ZMod 17) × ZMod 17) → RidgeBall17 :=
  fun S =>
    ⟨empRidgeMinimizer (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
        (by norm_num : (0 : ℝ) < 1) S,
     by
       have h := empRidgeMinimizer_frobNormSq_le (by norm_num : 1 ≤ 10000)
         (unitFourierFeatureMap π) oneHotLabelEnc (wd := 1) (B_y := 1)
         (by norm_num) (by norm_num)
         (fun y => by
           unfold oneHotLabelEnc
           have hpt : ∀ c : ZMod 17, (if c = y then (1 : ℝ) else 0) ^ 2 =
               if c = y then 1 else 0 := by intro c; split_ifs <;> norm_num
           simp_rw [hpt]; simp) S
       simpa using h⟩

private lemma exp_neg_le_one_div_twenty {x : ℝ} (hx : 3 ≤ x) :
    Real.exp (-x) ≤ (1 / 20 : ℝ) := by
  rw [Real.exp_neg]
  have hpow : (20 : ℝ) ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 10
    have hnum : (20 : ℝ) ≤ ∑ i ∈ Finset.range 10, (3 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hsum
  have hexp_ge : (20 : ℝ) ≤ Real.exp x := hpow.trans (Real.exp_le_exp.mpr hx)
  exact (inv_le_comm₀ (Real.exp_pos x) (by norm_num)).mpr (by linarith)

private lemma ridgeLearner17_whitebox_bounds (π : Equiv.Perm (ZMod 17))
    (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    (∀ W z, 0 ≤ (perturbedModAdd17Setting π f_emp).pointLoss W z ∧
      (perturbedModAdd17Setting π f_emp).pointLoss W z ≤ 2) ∧
    UniformLossStable (ridgeLearner17 π) (perturbedModAdd17Setting π f_emp).pointLoss
      (8 / ((10000 : ℝ) * 1)) := by
  have henc_eq : ∀ y : ZMod 17, ∑ c : ZMod 17, (oneHotLabelEnc y c) ^ 2 = 1 := by
    intro y
    unfold oneHotLabelEnc
    have hpt : ∀ c : ZMod 17, (if c = y then (1 : ℝ) else 0) ^ 2 = if c = y then 1 else 0 := by
      intro c; split_ifs <;> norm_num
    simp_rw [hpt]; simp
  have hΦ : ∀ x : ZMod 17 × ZMod 17, ∑ j : Fin (2 * 17), (unitFourierFeatureMap π x j) ^ 2 ≤ 1 :=
    fun x => le_of_eq (unitFourierFeatureMap_normSq π x)
  have hcs : ∀ (u v : ZMod 17 → ℝ), |∑ c : ZMod 17, u c * v c| ≤
      Real.sqrt (∑ c : ZMod 17, (u c) ^ 2) * Real.sqrt (∑ c : ZMod 17, (v c) ^ 2) := by
    intro u v
    have hu : 0 ≤ ∑ c : ZMod 17, (u c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ ∑ c : ZMod 17, (v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : |∑ c : ZMod 17, u c * v c| ^ 2 ≤
        (Real.sqrt (∑ c : ZMod 17, (u c) ^ 2) * Real.sqrt (∑ c : ZMod 17, (v c) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod 17)) u v
    nlinarith [abs_nonneg (∑ c : ZMod 17, u c * v c),
      mul_nonneg (Real.sqrt_nonneg (∑ c : ZMod 17, (u c) ^ 2))
        (Real.sqrt_nonneg (∑ c : ZMod 17, (v c) ^ 2))]
  have hres_le : ∀ (W : RidgeBall17) (z : (ZMod 17 × ZMod 17) × ZMod 17),
      Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c -
        oneHotLabelEnc z.2 c) ^ 2) ≤ 2 := by
    intro W z
    have hpred_sq :
        ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 ≤ 1 := by
      calc ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2
          ≤ 1 * frobNormSq W.1 := spectralPred_sq_sum_le _ W.1 z.1 (hΦ z.1)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left W.2 (by norm_num)
        _ = 1 := one_mul 1
    have hpred_norm :
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hpred_sq
    have hu : 0 ≤ ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ ∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn : 0 ≤ Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) +
        Real.sqrt (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by positivity
    have htri :
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c -
          oneHotLabelEnc z.2 c) ^ 2) ≤
        Real.sqrt (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) +
        Real.sqrt (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      have hexp :
          ∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 =
            (∑ c : ZMod 17, (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2) -
            2 * (∑ c : ZMod 17, spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c) +
            (∑ c : ZMod 17, (oneHotLabelEnc z.2 c) ^ 2) := by
        have hpt : ∀ c : ZMod 17,
            (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 =
              (spectralPred (unitFourierFeatureMap π) W.1 z.1 c) ^ 2 -
              2 * (spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c) +
              (oneHotLabelEnc z.2 c) ^ 2 := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith [neg_le_abs (∑ c : ZMod 17, spectralPred (unitFourierFeatureMap π) W.1 z.1 c * oneHotLabelEnc z.2 c),
        hcs (fun c => spectralPred (unitFourierFeatureMap π) W.1 z.1 c) (oneHotLabelEnc z.2)]
    rw [henc_eq z.2, Real.sqrt_one] at htri
    linarith
  constructor
  · intro W z
    change 0 ≤ (1 / 2 : ℝ) * ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 ∧
      (1 / 2 : ℝ) * ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 ≤ 2
    have hsum_nn : 0 ≤ ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨by positivity, ?_⟩
    have hsq : ∑ c : ZMod 17,
        (spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c) ^ 2 ≤ 4 := by
      rw [← Real.sq_sqrt hsum_nn]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hres_le W z) 2
    linarith
  · intro S i₀ z' z
    let W := ridgeLearner17 π S
    let W' := ridgeLearner17 π (Function.update S i₀ z')
    let r : ZMod 17 → ℝ := fun c => spectralPred (unitFourierFeatureMap π) W.1 z.1 c - oneHotLabelEnc z.2 c
    let r' : ZMod 17 → ℝ := fun c => spectralPred (unitFourierFeatureMap π) W'.1 z.1 c - oneHotLabelEnc z.2 c
    have hdiff_eq :
        (perturbedModAdd17Setting π f_emp).pointLoss W z -
          (perturbedModAdd17Setting π f_emp).pointLoss W' z =
        (1 / 2 : ℝ) * ∑ c : ZMod 17, (r c + r' c) * (r c - r' c) := by
      change (1 / 2 : ℝ) * (∑ c : ZMod 17, (r c) ^ 2) - (1 / 2 : ℝ) * (∑ c : ZMod 17, (r' c) ^ 2) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => by ring
    have hadd_norm : Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) ≤ 4 := by
      have hu : 0 ≤ ∑ c : ZMod 17, (r c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv : 0 ≤ ∑ c : ZMod 17, (r' c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn : 0 ≤ Real.sqrt (∑ c : ZMod 17, (r c) ^ 2) + Real.sqrt (∑ c : ZMod 17, (r' c) ^ 2) := by positivity
      have htri : Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) ≤
          Real.sqrt (∑ c : ZMod 17, (r c) ^ 2) + Real.sqrt (∑ c : ZMod 17, (r' c) ^ 2) := by
        rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_le_sqrt ?_
        have hexp : ∑ c : ZMod 17, (r c + r' c) ^ 2 =
            (∑ c : ZMod 17, (r c) ^ 2) + 2 * (∑ c : ZMod 17, r c * r' c) + (∑ c : ZMod 17, (r' c) ^ 2) := by
          have hpt : ∀ c : ZMod 17, (r c + r' c) ^ 2 = (r c) ^ 2 + 2 * (r c * r' c) + (r' c) ^ 2 :=
            fun _ => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
        linarith [(le_abs_self _).trans (hcs r r')]
      linarith [hres_le W z, hres_le W' z]
    have hsub_pred : ∀ c : ZMod 17, r c - r' c =
        spectralPred (unitFourierFeatureMap π) (fun c' j => W.1 c' j - W'.1 c' j) z.1 c := by
      intro c
      dsimp only [r, r']
      unfold spectralPred
      have h1 : (∑ j : Fin (2 * 17), W.1 c j * unitFourierFeatureMap π z.1 j) -
          (∑ j : Fin (2 * 17), W'.1 c j * unitFourierFeatureMap π z.1 j) =
          ∑ j : Fin (2 * 17), (W.1 c j - W'.1 c j) * unitFourierFeatureMap π z.1 j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hsub_norm : Real.sqrt (∑ c : ZMod 17, (r c - r' c) ^ 2) ≤ 4 / (10000 : ℝ) := by
      have hsq_le : ∑ c : ZMod 17, (r c - r' c) ^ 2 ≤
          1 * frobNormSq (fun c' j => W.1 c' j - W'.1 c' j) := by
        simp_rw [hsub_pred]
        exact spectralPred_sq_sum_le _ _ z.1 (hΦ z.1)
      have hfrob := empRidgeMinimizer_replaceOne_frob_le (by norm_num : 1 ≤ 10000)
        (unitFourierFeatureMap π) oneHotLabelEnc (wd := 1) (R_sq := 1) (B_y := 1)
        (by norm_num) (by norm_num) (by norm_num) hΦ (fun y => by rw [henc_eq y]; norm_num) S i₀ z'
      have hfrob' : Real.sqrt (frobNormSq (fun c' j => W.1 c' j - W'.1 c' j)) ≤ 4 / (10000 : ℝ) := by
        have hnum : (2 * Real.sqrt 1 * (1 + Real.sqrt 1 * (1 / Real.sqrt 1))) /
            (((10000 : ℕ) : ℝ) * 1) = 4 / (10000 : ℝ) := by norm_num
        rwa [hnum] at hfrob
      calc Real.sqrt (∑ c : ZMod 17, (r c - r' c) ^ 2)
          ≤ Real.sqrt (frobNormSq (fun c' j => W.1 c' j - W'.1 c' j)) :=
            Real.sqrt_le_sqrt (by simpa using hsq_le)
        _ ≤ 4 / (10000 : ℝ) := hfrob'
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ c : ZMod 17, (r c + r' c) * (r c - r' c)|
        ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ c : ZMod 17, (r c + r' c) ^ 2) *
            Real.sqrt (∑ c : ZMod 17, (r c - r' c) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (4 * (4 / (10000 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hadd_norm hsub_norm (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
      _ = 8 / ((10000 : ℝ) * 1) := by norm_num

/-- **Concrete Certified Instance A1 (Perturbed Modular Addition `p = 17`, Full Group-Law Tester):**
instantiates the full white-box (`B = 2, C = 8, wd = 1, n = 10000`) + black-box
(`GroupLawTester.relabelGroupCheck`, `c = 17^3 = 4913`, `τ = 0`, `t = 1 / 491300`, `ε_hat = 1/100`,
`m_loc = 400000000000`, `δ_loc ≤ 1/20`) + coupled McDiarmid stability transfer (`η = 1/5`,
`δ_train ≤ 1/20`) pipeline for ANY unknown target `f_emp` (in particular `perturbedModAdd17`):
1. On `(sampleLaw Q 400000000000).prod s_emp.sampling`, accepting while realized trained risk exceeds
   `8008 / 10000` (`= 0.5008 + 0.10 + 0.20`) has joint probability at most `1 / 10` (`1/20 + 1/20`);
2. The certified ceiling `8008 / 10000` is **strictly non-vacuous** below the 17-class chance
   baseline `16 / 17` (`0.8008 < 0.9412 < 1`);
3. By contrast, naive dataset-TV transfer `0.5008 + 2 * (10000 + 1) * (1 / 100)` exceeds `200 > 1`
   (completely vacuous). -/
theorem perturbedModAdd17_end_to_end_cert
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17 × ZMod 17))) 400000000000).prod
        (perturbedModAdd17Setting π f_emp).sampling)
        {p | Bridge.Accepts relabelGroupCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) < (perturbedModAdd17Setting π f_emp).risk (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) ∧
    ((8008 / 10000 : ℝ) < (16 / 17 : ℝ)) ∧
    ((200 : ℝ) < (1 / 2 + 8 / 10000 : ℝ) + 2 * ((10000 : ℝ) + 1) * (1 / 100)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let s_emp := perturbedModAdd17Setting π f_emp
  let Q : Measure (ZMod 17 × ZMod 17 × ZMod 17) := uniformOn Set.univ
  have hres : ResidualAssumptions s_emp Q f_emp :=
    { queryAccessIID := inferInstance
      trainAccessIID := rfl
      labelFidelityA4 := fun x => Kernel.deterministic_apply (measurable_of_countable f_emp) x
      populationProb := by
        change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
        infer_instance }
  obtain ⟨hbound, hstab⟩ := ridgeLearner17_whitebox_bounds π f_emp
  have hR : ∀ g ∈ hypothesisClass 17,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (ridgeLearner17 π S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) 10000) ≤
        (1 / 2 + 8 / 10000 : ℝ) := by
    intro g _
    let ρ_g := dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))
    have : IsProbabilityMeasure ρ_g := by
      change IsProbabilityMeasure ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
        Kernel.deterministic g (measurable_of_countable g))
      infer_instance
    have h := empRidgeMinimizer_expected_risk_le_half_add_stability
      (by norm_num : 1 ≤ 10000) ρ_g (unitFourierFeatureMap π) (wd := 1) (R_sq := 1)
      (by norm_num) (by norm_num) (fun x => le_of_eq (unitFourierFeatureMap_normSq π x))
    have hnum : (1 / 2 : ℝ) + (2 * 1 * (1 + Real.sqrt 1 / Real.sqrt 1) ^ 2) /
        (((10000 : ℕ) : ℝ) * 1) = 1 / 2 + 8 / 10000 := by norm_num
    rw [hnum] at h
    have hpoint : ∀ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) =
        risk ρ_g (ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizer (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
            (by norm_num : (0 : ℝ) < 1) S) := fun _ => rfl
    change ∫ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) ∂sampleLaw ρ_g 10000 ≤ _
    simp_rw [hpoint]
    exact h
  have hmain := empirical_bridge_end_to_end_guarantee (by norm_num : 1 ≤ 10000)
    (m_loc := 400000000000) s_emp Q f_emp hres
    (c := ((17 ^ 3 : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
    relabelGroupCheck_localToGlobal_prime (Set.toFinite _).measurableSet
    (ridgeLearner17 π) (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 491300) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound hstab hR
  have hε_eq :
      ((((17 ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((0 : ℝ) + 1 / 491300)).toReal) = (1 / 100 : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hthresh :
      (1 / 2 + 8 / 10000 : ℝ) + (2 + 8 / 1) *
        ((((17 ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((0 : ℝ) + 1 / 491300)).toReal) + 1 / 5 =
        8008 / 10000 := by
    rw [hε_eq]
    norm_num
  rw [hthresh] at hmain
  have hloc_le : Real.exp (-2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2 =
        -(2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  have htr_le : Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 =
        -(2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  refine ⟨hmain.trans ?_, by norm_num, by norm_num⟩
  calc ENNReal.ofReal (Real.exp (-2 * (400000000000 : ℝ) * (1 / 491300 : ℝ) ^ 2)) +
        ENNReal.ofReal (Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2))
      ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) :=
        add_le_add (ENNReal.ofReal_le_ofReal hloc_le) (ENNReal.ofReal_le_ofReal htr_le)
    _ = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- **Concrete Certified Instance A2 (Sharp Dimension-Free `commCheck` at `m_loc = 4000` Queries):**
using `GroupLawTester.commCheck_localToGlobal_half` (`c = 1/2`, independent of `p = 17`), only
`m_loc = 4000` pair queries certify `ε_hat = (1/2) * (1/50) = 1/100` at `δ_loc ≤ 1/20`, coupling
with `ridgeLearner17` (`n = 10000, wd = 1, η = 1/5, δ_train ≤ 1/20`) on `perturbedModAdd17` to give
the identical non-vacuous bound `8008 / 10000 < 16 / 17` at joint confidence `≥ 90%`. -/
theorem perturbedModAdd17_comm_sharp_end_to_end_cert
    (π : Equiv.Perm (ZMod 17)) (f_emp : ZMod 17 × ZMod 17 → ZMod 17) :
    ((sampleLaw (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) 4000).prod
        (perturbedModAdd17Setting π f_emp).sampling)
        {p | Bridge.Accepts commCheck f_emp 0 p.1 ∧
          (8008 / 10000 : ℝ) < (perturbedModAdd17Setting π f_emp).risk (ridgeLearner17 π p.2)} ≤
      ENNReal.ofReal (1 / 10) := by
  let s_emp := perturbedModAdd17Setting π f_emp
  let Q : Measure (ZMod 17 × ZMod 17) := uniformOn Set.univ
  have hres : ResidualAssumptions s_emp Q f_emp :=
    { queryAccessIID := inferInstance
      trainAccessIID := rfl
      labelFidelityA4 := fun x => Kernel.deterministic_apply (measurable_of_countable f_emp) x
      populationProb := by
        change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod 17 × ZMod 17)))
        infer_instance }
  obtain ⟨hbound, hstab⟩ := ridgeLearner17_whitebox_bounds π f_emp
  have hR : ∀ g ∈ symmetricClass 17,
      ∫ S, risk (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g)))
          s_emp.pointLoss (ridgeLearner17 π S)
        ∂(sampleLaw (dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))) 10000) ≤
        (1 / 2 + 8 / 10000 : ℝ) := by
    intro g _
    let ρ_g := dataLaw s_emp.population (Kernel.deterministic g (measurable_of_countable g))
    have : IsProbabilityMeasure ρ_g := by
      change IsProbabilityMeasure ((uniformOn (Set.univ : Set (ZMod 17 × ZMod 17))) ⊗ₘ
        Kernel.deterministic g (measurable_of_countable g))
      infer_instance
    have h := empRidgeMinimizer_expected_risk_le_half_add_stability
      (by norm_num : 1 ≤ 10000) ρ_g (unitFourierFeatureMap π) (wd := 1) (R_sq := 1)
      (by norm_num) (by norm_num) (fun x => le_of_eq (unitFourierFeatureMap_normSq π x))
    have hnum : (1 / 2 : ℝ) + (2 * 1 * (1 + Real.sqrt 1 / Real.sqrt 1) ^ 2) /
        (((10000 : ℕ) : ℝ) * 1) = 1 / 2 + 8 / 10000 := by norm_num
    rw [hnum] at h
    have hpoint : ∀ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) =
        risk ρ_g (ridgeSqLoss (unitFourierFeatureMap π) oneHotLabelEnc)
          (empRidgeMinimizer (by norm_num : 1 ≤ 10000) (unitFourierFeatureMap π) oneHotLabelEnc
            (by norm_num : (0 : ℝ) < 1) S) := fun _ => rfl
    change ∫ S, risk ρ_g s_emp.pointLoss (ridgeLearner17 π S) ∂sampleLaw ρ_g 10000 ≤ _
    simp_rw [hpoint]
    exact h
  have hmain := empirical_bridge_end_to_end_guarantee (by norm_num : 1 ≤ 10000)
    (m_loc := 4000) s_emp Q f_emp hres
    (c := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
    commCheck_localToGlobal_half (Set.toFinite _).measurableSet
    (ridgeLearner17 π) (B := 2) (C := 8) (wd := 1) (b := 1 / 2 + 8 / 10000)
    (τ := 0) (t := 1 / 50) (η := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound hstab hR
  have hε_eq : (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((0 : ℝ) + 1 / 50)).toReal = (1 / 100 : ℝ) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hthresh :
      (1 / 2 + 8 / 10000 : ℝ) + (2 + 8 / 1) *
        (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((0 : ℝ) + 1 / 50)).toReal + 1 / 5 =
        8008 / 10000 := by
    rw [hε_eq]
    norm_num
  rw [hthresh] at hmain
  have hloc_le : Real.exp (-2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2 = -(2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  have htr_le : Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ≤ 1 / 20 := by
    have h3 : (3 : ℝ) ≤ 2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 := by norm_num
    have heq : -2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2 =
        -(2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2) := by ring
    rw [heq]
    exact exp_neg_le_one_div_twenty h3
  refine hmain.trans ?_
  calc ENNReal.ofReal (Real.exp (-2 * (4000 : ℝ) * (1 / 50 : ℝ) ^ 2)) +
        ENNReal.ofReal (Real.exp (-2 * (10000 : ℝ) * (1 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2 / (8 : ℝ) ^ 2))
      ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) :=
        add_le_add (ENNReal.ofReal_le_ofReal hloc_le) (ENNReal.ofReal_le_ofReal htr_le)
    _ = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end ConcreteModAdd17

/-! ## Section 5: Real-Data Bridge Interface (`EmpiricalDatasetLocalizationCert`) & `digits-8x8` -/

section RealDataBridge

/-- **Real-Data Bridge Interface (`docs/proposals/real-task-library.md`):**
packages an empirical dataset's unknown reference law `refLaw` (`P`, e.g., held-out/source) and
deployment law `deployLaw` (`Q`), split sizes (`m_train`, `m_heldout`), finite `[0, 1]`-valued
measurable test battery `tests`, loss functional `loss`, and two-sample IPM tester parameters
`(τ, s)`. The IID sampling premises for `refLaw` and `deployLaw` are explicitly untestable residual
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
wrapping `Bridge.Sampling.soundness` and `Bridge.Sampling.risk_transfer`, certifies on `m` IID pairs
from `twoSampleLaw cert.refLaw cert.deployLaw m` that:
1. Accepting while the true battery IPM exceeds `τ + 2 * s` has probability at most
   `4 * |tests| * exp (-2 * m * s²)`;
2. With probability at least `1 - 4 * |tests| * exp (-2 * m * s²)`, acceptance forces
   `|risk P loss θ - risk Q loss θ| ≤ τ + 2 * s` simultaneously for every `θ` with `loss θ ∈ tests`. -/
theorem empirical_dataset_ipm_soundness_and_transfer
    {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ) {m : ℕ} (hm : 0 < m) :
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
  ⟨Sampling.soundness hm cert.hs cert.hτ cert.ht cert.hb,
    Sampling.risk_transfer hm cert.hs cert.hτ cert.ht cert.hb cert.loss⟩

/-- **Coupled Held-Out Binomial + Two-Sample IPM Deployment Transfer (`μ_held × μ_ipm`):**
on the single product probability space
`(sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm)`:
for a fixed trained model `θ₀` (e.g., frozen after training on `m_train` rows under protocol A2)
whose `{0, 1}` loss belongs to `cert.tests`:
- Step 1 (Exact binomial held-out certificate on `n_held` rows): `binomCdf n_held k p_cert ≤ δ_held`;
- Step 2 (Two-sample IPM localization on `m_ipm` pairs): `4 * |tests| * exp (-2 * m_ipm * s²)`;
together certify that observing `empRisk ≤ q` on the held-out split AND IPM acceptance at threshold
`τ` while the **unknown deployment risk** `risk deployLaw loss θ₀` exceeds `p_cert + τ + 2 * s` has
joint probability at most `ENNReal.ofReal δ_held + 4 * |tests| * exp (-2 * m_ipm * s²)`. -/
theorem coupled_heldout_binomial_and_ipm_transfer
    {Z Θ : Type*} [MeasurableSpace Z]
    (cert : EmpiricalDatasetLocalizationCert Z Θ)
    {n_held m_ipm k : ℕ} (hm : 0 < m_ipm)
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
  have : IsProbabilityMeasure (twoSampleLaw cert.refLaw cert.deployLaw m_ipm) := by
    unfold twoSampleLaw
    infer_instance
  have hmeas_θ : Measurable (cert.loss θ₀) := cert.ht (cert.loss θ₀) hθ₀
  by_cases hrisk_ref : p_cert < risk cert.refLaw cert.loss θ₀
  · let E_held : Set (Fin n_held → Z) := {s | empRisk cert.loss s θ₀ ≤ q}
    have hE_held : MeasurableSet E_held :=
      measurableSet_le (measurable_empRisk (ℓ := cert.loss) hmeas_θ) measurable_const
    have hsub :
        {p : (Fin n_held → Z) × ((Fin m_ipm → Z) × (Fin m_ipm → Z)) |
          empRisk cert.loss p.1 θ₀ ≤ q ∧
            Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) p.2 ∧
            p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀} ⊆
          Prod.fst ⁻¹' E_held := fun p hp => hp.1
    have hbin := testSet_bound (D := cert.refLaw) (ℓ := cert.loss) (h := θ₀) (n := n_held)
      (k := k) h01 hmeas_θ hp hq hcdf
    have hheld_le : sampleLaw cert.refLaw n_held E_held ≤ ENNReal.ofReal δ_held := by
      simpa [E_held, hrisk_ref] using hbin
    calc ((sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm)) _
        ≤ ((sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm))
            (Prod.fst ⁻¹' E_held) := measure_mono hsub
      _ = sampleLaw cert.refLaw n_held E_held :=
          measurePreserving_fst.measure_preimage hE_held.nullMeasurableSet
      _ ≤ ENNReal.ofReal δ_held := hheld_le
      _ ≤ ENNReal.ofReal δ_held +
            4 * (cert.tests.card : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2)) := le_self_add
  · have href_le : risk cert.refLaw cert.loss θ₀ ≤ p_cert := not_lt.mp hrisk_ref
    by_cases hipm : ENNReal.ofReal (cert.τ + 2 * cert.s) <
        ipmDist (battery cert.tests cert.ht cert.hb) cert.refLaw cert.deployLaw
    · let E_ipm : Set ((Fin m_ipm → Z) × (Fin m_ipm → Z)) :=
        {x | Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) x}
      have hE_ipm : MeasurableSet E_ipm := by
        have heq : E_ipm =
            ⋂ t : ↥cert.tests,
              {x : (Fin m_ipm → Z) × (Fin m_ipm → Z) |
                ENNReal.ofReal |sampleMean t.val x.1 - sampleMean t.val x.2| ≤
                  ENNReal.ofReal cert.τ} := by
          ext x
          simp [E_ipm, Sampling.Accepts, Sampling.statistic, Finset.sup_le_iff, Subtype.forall]
        rw [heq]
        refine MeasurableSet.iInter fun t => ?_
        have hm_t : Measurable (sampleMean (m := m_ipm) t.val) :=
          measurable_empRisk (ℓ := id) (cert.ht t.val t.property)
        exact measurableSet_le
          (continuous_abs.measurable.comp
            ((hm_t.comp measurable_fst).sub (hm_t.comp measurable_snd))).ennreal_ofReal
          measurable_const
      have hsub :
          {p : (Fin n_held → Z) × ((Fin m_ipm → Z) × (Fin m_ipm → Z)) |
            empRisk cert.loss p.1 θ₀ ≤ q ∧
              Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) p.2 ∧
              p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀} ⊆
            Prod.snd ⁻¹' E_ipm := fun p hp => hp.2.1
      have hsnd := Sampling.soundness (P := cert.refLaw) (Q := cert.deployLaw) (m := m_ipm)
        hm cert.hs cert.hτ cert.ht cert.hb
      have hipm_le : twoSampleLaw cert.refLaw cert.deployLaw m_ipm E_ipm ≤
          4 * (cert.tests.card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2)) := by
        simpa [E_ipm, hipm] using hsnd
      calc ((sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm)) _
          ≤ ((sampleLaw cert.refLaw n_held).prod (twoSampleLaw cert.refLaw cert.deployLaw m_ipm))
              (Prod.snd ⁻¹' E_ipm) := measure_mono hsub
        _ = twoSampleLaw cert.refLaw cert.deployLaw m_ipm E_ipm :=
            measurePreserving_snd.measure_preimage hE_ipm.nullMeasurableSet
        _ ≤ 4 * (cert.tests.card : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2)) := hipm_le
        _ ≤ ENNReal.ofReal δ_held +
              4 * (cert.tests.card : ℝ≥0∞) *
                ENNReal.ofReal (Real.exp (-2 * (m_ipm : ℝ) * cert.s ^ 2)) := le_add_self
    · have hipm_le : ipmDist (battery cert.tests cert.ht cert.hb) cert.refLaw cert.deployLaw ≤
          ENNReal.ofReal (cert.τ + 2 * cert.s) := not_lt.mp hipm
      have hgap_enn := (Sampling.risk_gap_le (P := cert.refLaw) (Q := cert.deployLaw)
        cert.ht cert.hb hθ₀).trans hipm_le
      have hgap : |risk cert.refLaw cert.loss θ₀ - risk cert.deployLaw cert.loss θ₀| ≤
          cert.τ + 2 * cert.s :=
        (ENNReal.ofReal_le_ofReal_iff (by linarith [cert.hτ, cert.hs])).mp hgap_enn
      have hdep_le : risk cert.deployLaw cert.loss θ₀ ≤ p_cert + cert.τ + 2 * cert.s := by
        have h1 : risk cert.deployLaw cert.loss θ₀ - risk cert.refLaw cert.loss θ₀ ≤
            cert.τ + 2 * cert.s := by
          rw [abs_sub_comm] at hgap
          exact (le_abs_self _).trans hgap
        linarith
      have hempty :
          {p : (Fin n_held → Z) × ((Fin m_ipm → Z) × (Fin m_ipm → Z)) |
            empRisk cert.loss p.1 θ₀ ≤ q ∧
              Sampling.Accepts cert.tests (ENNReal.ofReal cert.τ) p.2 ∧
              p_cert + cert.τ + 2 * cert.s < risk cert.deployLaw cert.loss θ₀} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hgt⟩
        linarith
      rw [hempty, measure_empty]
      exact bot_le

/-- **Provably Untestable Residual Assumption (`IID` vs. `MixtureOfIID`):**
wrapping `Bridge.Limits.mixtureOfIID_undetectable'`, any measurable `[0, 1]`-valued dataset test `φ`
on `m` observations whose rejection rate is at most `α` under every IID law in `laws` ALSO has
rejection rate at most `α` under every non-IID mixture `S` of those laws — proving that the IID
assumption (A1) in `EmpiricalDatasetLocalizationCert` cannot be eliminated by finite-sample testing. -/
theorem empirical_dataset_iid_vs_mixture_untestable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : ℕ)
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))} [IsProbabilityMeasure M]
    {S : Measure (Fin m → X × Y)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin m → X × Y) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ m) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α :=
  Bridge.Limits.mixtureOfIID_undetectable' hM hS hφ hφ_one hLevel

/-- Kernel-checked integer binomial tail for the exact `digits-8x8` held-out split (`n = 397`,
`k = 16` errors, Clopper–Pearson ceiling `p = 303 / 5000 = 6.06%`, confidence `δ = 1 / 20`). -/
theorem digits8x8_tailNumerator_le :
    20 * tailNumerator 397 16 303 5000 ≤ 5000 ^ 397 := by decide +kernel

theorem digits8x8_binomCdf_le : binomCdf 397 16 (303 / 5000 : ℝ) ≤ 1 / 20 := by
  have h := (Nat.cast_le (α := ℝ)).2 digits8x8_tailNumerator_le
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

/-- **Concrete Non-Vacuous `digits-8x8` Real-Data Bridge Certificate (`train = 1400, heldout = 397`):**
instantiates `EmpiricalDatasetLocalizationCert` at the exact `digits-8x8` split sizes
(`m_train = 1400`, `m_heldout = 397`, `16 / 397` held-out errors, `|tests| ≤ 10`, IPM threshold
`τ = 1 / 20 = 0.05`) and proves:
1. **Coupled held-out + IPM deployment risk guarantee (`m_ipm = 397`, `s = 1 / 10`):** observing
   `≤ 16 / 397` held-out error on `P` AND IPM acceptance at `τ = 0.05` certifies unknown deployment
   risk `risk Q loss θ₀ ≤ 1553 / 5000` (`31.06% < 9 / 10` 10-class chance baseline!) except with
   joint failure probability at most `1 / 10` (`1/20 + 1/20`);
2. **Train-size two-sample IPM shift transfer (`m_train = 1400`, `s = 1 / 16`):** with probability
   at least `19 / 20`, IPM acceptance at `τ = 0.05` certifies `|risk P loss θ - risk Q loss θ| ≤ 7 / 40`
   (`17.5%`) simultaneously for every test loss in the battery;
3. **Explicit untestable residual barrier:** at both `n = 1400` and `n = 397`, every level-`α`
   IID dataset test remains level-`α` against arbitrary mixtures of IID laws. -/
theorem digits8x8_bridge_cert_nonvacuous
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
        [IsProbabilityMeasure M] (S : Measure (Fin n_split → X × Y)),
        (∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ) →
        Sampling.MixtureOfIID M S →
        ∀ (φ : (Fin n_split → X × Y) → ℝ≥0∞), Measurable φ → (∀ d, φ d ≤ 1) →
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
    (k := 16) (by norm_num) hθ₀ h01 (p_cert := 303 / 5000) (q := 16 / 397) (δ_held := 1 / 20)
    (by norm_num) (by norm_num) digits8x8_binomCdf_le
  have hsum_num : (303 / 5000 : ℝ) + 1 / 20 + 2 * (1 / 10) = 1553 / 5000 := by norm_num
  have htr_1400 := (empirical_dataset_ipm_soundness_and_transfer certTrain (m := 1400) (by norm_num)).2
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
  · intro n_split laws M _ S hM hS φ hφ hφ_one α hLevel
    exact empirical_dataset_iid_vs_mixture_untestable n_split hM hS hφ hφ_one hLevel

end RealDataBridge

end OpenTheory.Bridge.Generative.EmpiricalBridgeCert
