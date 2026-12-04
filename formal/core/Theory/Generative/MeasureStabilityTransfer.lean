import Assumptions.Basic
import Assumptions.Near
import Assumptions.Sampling
import Assumptions.Generative.Contexts
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.Wasserstein
import Theory.Generative.CoupledStabilityAndRobustness
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # General Measure-Theoretic Algorithmic Stability, Pure DP, and Trained-Learner `NearTransfer`

Lifts OpenTheory's algorithmic stability, differential privacy, and trained-learner distribution
transfer theory off `[Fintype Z]` to **arbitrary measurable spaces `(Z, MeasurableSpace Z)`**
(including continuous Euclidean spaces `ℝ` and `ℝ^d × ℝ`):

1. **General Measure-Theoretic Bousquet–Elisseeff Uniform Stability (`uniformStability_expected_genGap_le_general`):**
   For ANY measurable space `Z`, ANY probability measure `P` (`[IsProbabilityMeasure P]`), `n ≥ 1`,
   and any measurable `β`-uniformly loss-stable learner `A : (Fin n → Z) → Θ`, proves
   `|∫ S, (risk P loss (A S) - empRisk loss S (A S)) ∂(sampleLaw P n)| ≤ β` via Fubini
   (`integral_prod`) and the measure-preserving coordinate-swap `MeasurableEquiv`
   (`measurePreserving_swapCoordMeasEquiv`), plus a general-space `CoupledContext` lift.

2. **General Measure-Theoretic Pure Differential Privacy (`pureDPKernel_expected_genGap_le_general`):**
   For ANY measurable spaces `Z` and `Θ` (zero `[Fintype]`) and any `ε_dp`-pure-DP Markov kernel
   `K : Kernel (Fin n → Z) Θ`, proves `pureDPKernel_implies_uniformLossStable` directly via
   measure domination `μ ≤ c • ν` and deduces
   `|∫ S, (∫ θ, (risk P loss θ - empRisk loss S θ) ∂(K S)) ∂(sampleLaw P n)| ≤ B * (exp ε_dp - 1)`
   (and `≤ 2 * B * ε_dp` for `0 ≤ ε_dp ≤ 1`), plus general-space Pure-DP `NearTransfer`.

3. **General Measure-Theoretic Trained-Learner `NearTransfer` (Coupling, TV, KL-Pinsker, `taskDist`,
   and Wasserstein `W₁`):**
   * Explicit Hahn-decomposition maximal coupling (`exists_maximal_tv_coupling_decomp`) and
     coordinate-splitting hybrid telescoping on the `n`-fold product coupling `Measure.pi (fun _ => γ)`
     without needing `[Fintype Z]` or even diagonal measurability.
   * General-space **TV Trained-Learner `NearTransfer`** (`≤ (B + n * β) * (tvDist ρ ρ').toReal`),
     **general-coupling `NearTransfer`** (`≤ (B + n * β) * ε`), **product-measure TV subadditivity**
     (`(tvDist (sampleLaw ρ n) (sampleLaw ρ' n)).toReal ≤ n * (tvDist ρ ρ').toReal`),
     **`n`-independent regularized ERM / ridge transfer** (`≤ (B + C / wd) * ε`),
     **KL-Pinsker lift**, and **general-space `Assumptions.taskDist` lift**.
   * **Wasserstein `W₁` Trained-Learner `NearTransfer`** (`trained_learner_wasserstein1_near_transfer`)
     on arbitrary Borel pseudometric spaces (`≤ (L_z + n * β_W) * (wasserstein1 ρ ρ').toReal`, and
     `n`-independent `(L_z + C / wd) * (wasserstein1 ρ ρ').toReal`), remaining tight even for
     spatially shifted continuous measures.

4. **Concrete Continuous-Space Non-Vacuous Witnesses on `ℝ` and `Fin d → ℝ`:**
   Instantiates continuous Bousquet–Elisseeff stability, continuous Pure-DP generalization,
   continuous TV transfer, and continuous Wasserstein `W₁` transfer on explicit Lebesgue uniform
   measures on `ℝ` and `Fin 8 → ℝ`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal BigOperators

namespace OpenTheory.Generative.MeasureStabilityTransfer

open OpenTheory.Assumptions
open OpenTheory.Probability
open OpenTheory.Generative
open OpenTheory.Generative.CoupledStabilityAndRobustness

/-! ## Section 1: Measure-Preserving Coordinate Exchange & General Bousquet–Elisseeff Stability -/

section GeneralBousquetElisseeff

/-- Coordinate-exchange measurable equivalence `(S, z') ↦ (Function.update S i z', S i)` on
`(Fin n → Z) × Z` for an arbitrary measurable space `Z`. -/
def swapCoordMeasEquiv {n : ℕ} {Z : Type*} [MeasurableSpace Z] (i : Fin n) :
    ((Fin n → Z) × Z) ≃ᵐ ((Fin n → Z) × Z) :=
  ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) => Z)
      (Equiv.swap (some i) none))).trans
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z))

/-- Explicit evaluation formula for `swapCoordMeasEquiv i`. -/
theorem swapCoordMeasEquiv_apply {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (i : Fin n) (S : Fin n → Z) (z' : Z) :
    swapCoordMeasEquiv i (S, z') = (Function.update S i z', S i) := by
  have hfwd : ∀ (f : Option (Fin n) → Z),
      MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z) f =
        (fun j : Fin n => f (some j), f none) := by
    intro f
    rfl
  have hsymm_some : ∀ (j : Fin n),
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).symm (S, z') (some j) = S j := by
    intro j
    have := congrArg (fun p => p.1 j)
      ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).apply_symm_apply (S, z'))
    simpa [hfwd] using this
  have hsymm_none :
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).symm (S, z') none = z' := by
    have := congrArg Prod.snd
      ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).apply_symm_apply (S, z'))
    simpa [hfwd] using this
  have hpi : ∀ (f : Option (Fin n) → Z) (x : Option (Fin n)),
      Equiv.piCongrLeft (fun _ : Option (Fin n) => Z) (Equiv.swap (some i) none) f x =
        f ((Equiv.swap (some i) none) x) := by
    intro f x
    have := Equiv.piCongrLeft_apply_apply (fun _ : Option (Fin n) => Z)
      (Equiv.swap (some i) none) f ((Equiv.swap (some i) none) x)
    simpa [Equiv.swap_apply_self] using this
  unfold swapCoordMeasEquiv
  simp only [MeasurableEquiv.trans_apply, hfwd, MeasurableEquiv.coe_piCongrLeft]
  apply Prod.ext
  · funext j
    dsimp only
    rw [hpi]
    by_cases hj : j = i
    · subst hj
      rw [Equiv.swap_apply_left, hsymm_none, Function.update_self]
    · have hne : (some j : Option (Fin n)) ≠ some i := (Option.some_injective _).ne hj
      have hne' : (some j : Option (Fin n)) ≠ none := Option.some_ne_none j
      rw [Equiv.swap_apply_of_ne_of_ne hne hne', hsymm_some, Function.update_of_ne hj]
  · dsimp only
    rw [hpi, Equiv.swap_apply_right, hsymm_some]

/-- `swapCoordMeasEquiv i` preserves the product measure `(sampleLaw P n).prod P` on ANY
measurable space `Z` and ANY probability measure `P` (zero `Fintype` assumption). -/
theorem measurePreserving_swapCoordMeasEquiv {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (i : Fin n) :
    MeasurePreserving (swapCoordMeasEquiv i)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P) := by
  let eOpt : (Option (Fin n) → Z) ≃ᵐ ((Fin n → Z) × Z) :=
    MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)
  have hsymm_mp : MeasurePreserving eOpt.symm
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P)
      (Measure.pi fun _ : Option (Fin n) => P) := by
    refine ⟨eOpt.symm.measurable, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin n) => P)
  have hfwd_mp : MeasurePreserving eOpt
      (Measure.pi fun _ : Option (Fin n) => P)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P) :=
    hsymm_mp.symm eOpt.symm
  have hswap_mp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) => Z) (Equiv.swap (some i) none))
      (Measure.pi fun _ : Option (Fin n) => P)
      (Measure.pi fun _ : Option (Fin n) => P) :=
    measurePreserving_piCongrLeft (fun _ : Option (Fin n) => P) (Equiv.swap (some i) none)
  exact hfwd_mp.comp (hswap_mp.comp hsymm_mp)

/-- **Theorem 1A (General Measure-Theoretic Bousquet–Elisseeff Expected Generalization Gap):**
For ANY measurable space `(Z, MeasurableSpace Z)`, ANY probability measure `P` on `Z` (zero
`Fintype`), ANY `n ≥ 1`, ANY `β`-uniformly loss-stable learner `A : (Fin n → Z) → Θ`, and any loss
whose product evaluation `(S, z) ↦ loss (A S) z` is integrable under `(sampleLaw P n).prod P` and
whose coordinate evaluation `S ↦ loss (A S) (S i)` is integrable under `sampleLaw P n`,
`|∫ S, (risk P loss (A S) - empRisk loss S (A S)) ∂(sampleLaw P n)| ≤ β`. -/
theorem uniformStability_expected_genGap_le_general
    {Z Θ : Type*} [MeasurableSpace Z]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {β : ℝ}
    (hstab : UniformLossStable A loss β)
    (hint_prod : Integrable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P))
    (hint_emp : ∀ i : Fin n, Integrable (fun S : Fin n → Z => loss (A S) (S i))
      (StatLean.StatisticalLearning.sampleLaw P n)) :
    |∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
        StatLean.StatisticalLearning.empRisk loss S (A S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤ β := by
  set μ : Measure (Fin n → Z) := StatLean.StatisticalLearning.sampleLaw P n
  have hμ_prob : IsProbabilityMeasure μ := by
    unfold μ StatLean.StatisticalLearning.sampleLaw
    infer_instance
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hint_risk : Integrable (fun S : Fin n → Z => StatLean.StatisticalLearning.risk P loss (A S)) μ := by
    simpa [StatLean.StatisticalLearning.risk] using hint_prod.integral_prod_left
  have hint_emp_tot :
      Integrable (fun S : Fin n → Z => StatLean.StatisticalLearning.empRisk loss S (A S)) μ := by
    unfold StatLean.StatisticalLearning.empRisk
    exact (integrable_finsetSum Finset.univ fun i _ => hint_emp i).const_mul (n : ℝ)⁻¹
  have hrisk_eq :
      ∫ S, StatLean.StatisticalLearning.risk P loss (A S) ∂μ =
        ∫ p : (Fin n → Z) × Z, loss (A p.1) p.2 ∂(μ.prod P) := by
    unfold StatLean.StatisticalLearning.risk
    exact (integral_prod (fun p : (Fin n → Z) × Z => loss (A p.1) p.2) hint_prod).symm
  have hexchange : ∀ i : Fin n,
      ∫ S, loss (A S) (S i) ∂μ =
        ∫ p : (Fin n → Z) × Z, loss (A (Function.update p.1 i p.2)) p.2 ∂(μ.prod P) := by
    intro i
    have hint_i_prod :
        Integrable (fun p : (Fin n → Z) × Z => loss (A p.1) (p.1 i)) (μ.prod P) :=
      (measurePreserving_fst (μ := μ) (ν := P)).integrable_comp_of_integrable (hint_emp i)
    have hstep1 :
        ∫ S, loss (A S) (S i) ∂μ =
          ∫ p : (Fin n → Z) × Z, loss (A p.1) (p.1 i) ∂(μ.prod P) := by
      have h1 := integral_prod (fun p : (Fin n → Z) × Z => loss (A p.1) (p.1 i)) hint_i_prod
      simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
        one_mul] at h1
      exact h1.symm
    rw [hstep1]
    have hmp := measurePreserving_swapCoordMeasEquiv (n := n) P i
    have hcomp := hmp.integral_comp' (g := fun p : (Fin n → Z) × Z => loss (A p.1) (p.1 i))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨S, z'⟩
    simp only [swapCoordMeasEquiv_apply, Function.update_self]
  have hint_upd : ∀ i : Fin n,
      Integrable (fun p : (Fin n → Z) × Z => loss (A (Function.update p.1 i p.2)) p.2)
        (μ.prod P) := by
    intro i
    have hint_i_prod :
        Integrable (fun p : (Fin n → Z) × Z => loss (A p.1) (p.1 i)) (μ.prod P) :=
      (measurePreserving_fst (μ := μ) (ν := P)).integrable_comp_of_integrable (hint_emp i)
    have hcomp := (measurePreserving_swapCoordMeasEquiv P i).integrable_comp_of_integrable
      hint_i_prod
    refine hcomp.congr (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨S, z'⟩
    simp only [Function.comp_apply, swapCoordMeasEquiv_apply, Function.update_self]
  have hemp_eq :
      ∫ S, StatLean.StatisticalLearning.empRisk loss S (A S) ∂μ =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z, loss (A (Function.update p.1 i p.2)) p.2 ∂(μ.prod P) := by
    unfold StatLean.StatisticalLearning.empRisk
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint_emp i]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hexchange i
  have hdiff :
      ∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
          StatLean.StatisticalLearning.empRisk loss S (A S)) ∂μ =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z,
            (loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2) ∂(μ.prod P) := by
    rw [integral_sub hint_risk hint_emp_tot, hrisk_eq, hemp_eq]
    have hrep :
        (∫ p : (Fin n → Z) × Z, loss (A p.1) p.2 ∂(μ.prod P)) =
          (n : ℝ)⁻¹ * ∑ _i : Fin n, ∫ p : (Fin n → Z) × Z, loss (A p.1) p.2 ∂(μ.prod P) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn_ne, one_mul]
    conv_lhs => rw [hrep]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_sub hint_prod (hint_upd i)).symm
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hterm_le : ∀ i : Fin n,
      |∫ p : (Fin n → Z) × Z,
          (loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2) ∂(μ.prod P)| ≤ β := by
    intro i
    have hnorm := norm_integral_le_of_norm_le_const (μ := μ.prod P) (C := β)
      (f := fun p : (Fin n → Z) × Z =>
        loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2)
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact hstab p.1 i p.2 p.2)
    simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  have hsum_le :
      |∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z,
            (loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2) ∂(μ.prod P)| ≤
        (n : ℝ) * β := by
    calc
      |∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z,
            (loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2) ∂(μ.prod P)|
          ≤ ∑ i : Fin n,
              |∫ p : (Fin n → Z) × Z,
                (loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2) ∂(μ.prod P)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, β := Finset.sum_le_sum fun i _ => hterm_le i
      _ = (n : ℝ) * β := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (n : ℝ)⁻¹ *
        |∑ i : Fin n,
          ∫ p : (Fin n → Z) × Z,
            (loss (A p.1) p.2 - loss (A (Function.update p.1 i p.2)) p.2) ∂(μ.prod P)|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * β) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    _ = β := by rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- **Theorem 1B (Bounded Measurable Bousquet–Elisseeff Corollary on Arbitrary Measurable Spaces):**
When `(S, z) ↦ loss (A S) z` is jointly measurable and bounded (`|loss θ z| ≤ B`), all
integrability hypotheses discharge automatically on ANY measurable space `Z`. -/
theorem uniformStability_expected_genGap_le_bounded
    {Z Θ : Type*} [MeasurableSpace Z]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, |loss θ z| ≤ B)
    (hstab : UniformLossStable A loss β) :
    |∫ S, (StatLean.StatisticalLearning.risk P loss (A S) -
        StatLean.StatisticalLearning.empRisk loss S (A S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤ β := by
  have hprod : Integrable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P) :=
    Integrable.of_bound hmeas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hbound (A p.1) p.2)
  have hemp : ∀ i : Fin n, Integrable (fun S : Fin n → Z => loss (A S) (S i))
      (StatLean.StatisticalLearning.sampleLaw P n) := by
    intro i
    have hmi : Measurable (fun S : Fin n → Z => loss (A S) (S i)) :=
      hmeas.comp (measurable_id.prodMk (measurable_pi_apply i))
    exact Integrable.of_bound hmi.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S => by rw [Real.norm_eq_abs]; exact hbound (A S) (S i))
  exact uniformStability_expected_genGap_le_general hn P A loss hstab hprod hemp

/-- **Theorem 1C (General-Space `CoupledContext` Bousquet–Elisseeff Lift — Zero `[Fintype]`):**
Lifts `uniformStability_expected_genGap_le_bounded` to arbitrary measurable `CoupledContext`
settings (continuous inputs `X`, continuous labels `Y`, continuous algorithmic randomness `Ω`). -/
theorem coupledContext_uniformStability_expected_genGap_le_general
    {X Y O Θ U Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Ω]
    {n : ℕ} (hn : 1 ≤ n)
    (ctx : CoupledContext X Y O Θ U Ω n)
    [IsProbabilityMeasure ctx.setting.law]
    [IsProbabilityMeasure ctx.noiseLaw]
    (hiid : Sampling.IID ctx.setting.law ctx.setting.sampling)
    {B β : ℝ}
    (hmeas : ∀ ω : Ω,
      Measurable (fun p : (Fin n → X × Y) × (X × Y) => ctx.setting.pointLoss (ctx.train ω p.1) p.2))
    (hbound : ∀ θ z, |ctx.setting.pointLoss θ z| ≤ B)
    (hstab : ∀ ω : Ω, UniformLossStable (ctx.train ω) ctx.setting.pointLoss β) :
    |∫ ω, (∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
        ∂ctx.setting.sampling) ∂ctx.noiseLaw| ≤ β := by
  have hpt : ∀ ω : Ω,
      |∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
          ∂ctx.setting.sampling| ≤ β := by
    intro ω
    rw [hiid]
    exact uniformStability_expected_genGap_le_bounded hn ctx.setting.law (ctx.train ω)
      ctx.setting.pointLoss (hmeas ω) hbound (hstab ω)
  have hnorm := norm_integral_le_of_norm_le_const (μ := ctx.noiseLaw) (C := β)
    (f := fun ω => ∫ S, (ctx.setting.risk (ctx.train ω S) - ctx.setting.empRisk S (ctx.train ω S))
      ∂ctx.setting.sampling)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
  simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm

end GeneralBousquetElisseeff

/-! ## Section 2: General Measure-Theoretic Pure Differential Privacy (`PureDPKernel`) -/

section GeneralPureDP

/-- **Pure Differential Privacy (`ε_dp`-DP) for Markov Kernel Learners on Arbitrary Measurable
Spaces:** replacing any single training example changes the probability of every measurable output
event `E ⊆ Θ` by at most `exp ε_dp`. -/
def PureDPKernel {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    (K : Kernel (Fin n → Z) Θ) (ε_dp : ℝ) : Prop :=
  ∀ (S : Fin n → Z) (i : Fin n) (z' : Z) (E : Set Θ),
    MeasurableSet E →
    K S E ≤ ENNReal.ofReal (Real.exp ε_dp) * K (Function.update S i z') E

/-- Measure-domination integral inequality on arbitrary measurable spaces: if `μ ≤ c • ν` for
finite measures `μ, ν` and `0 ≤ c`, then `∫ f dμ ≤ c * ∫ f dν` for every bounded nonnegative
measurable function `f`. -/
theorem integral_le_of_measure_le_smul {Θ : Type*} [MeasurableSpace Θ]
    (μ ν : Measure Θ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c B : ℝ} (hc : 0 ≤ c) (hdom : ∀ E : Set Θ, MeasurableSet E → μ E ≤ ENNReal.ofReal c * ν E)
    {f : Θ → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ θ, 0 ≤ f θ ∧ f θ ≤ B) :
    ∫ θ, f θ ∂μ ≤ c * ∫ θ, f θ ∂ν := by
  have hle_meas : μ ≤ ENNReal.ofReal c • ν := by
    rw [Measure.le_iff]
    intro E hE
    simpa [Measure.smul_apply, smul_eq_mul] using hdom E hE
  have hint_μ : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bound θ).1]; exact (hf_bound θ).2)
  have hint_ν : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bound θ).1]; exact (hf_bound θ).2)
  have hlint :
      ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ ≤ ENNReal.ofReal c * ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν := by
    calc
      ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ
          ≤ ∫⁻ θ, ENNReal.ofReal (f θ) ∂(ENNReal.ofReal c • ν) :=
            lintegral_mono' hle_meas le_rfl
      _ = ENNReal.ofReal c * ∫⁻ θ, ENNReal.ofReal (f θ) ∂ν :=
            lintegral_smul_measure _ _
  have hμ_eq := ofReal_integral_eq_lintegral_ofReal hint_μ
    (Filter.Eventually.of_forall fun θ => (hf_bound θ).1)
  have hν_eq := ofReal_integral_eq_lintegral_ofReal hint_ν
    (Filter.Eventually.of_forall fun θ => (hf_bound θ).1)
  rw [← hμ_eq, ← hν_eq, ← ENNReal.ofReal_mul hc] at hlint
  have hnn_μ : 0 ≤ ∫ θ, f θ ∂μ := integral_nonneg fun θ => (hf_bound θ).1
  have hnn_ν : 0 ≤ ∫ θ, f θ ∂ν := integral_nonneg fun θ => (hf_bound θ).1
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal hnn_μ, ENNReal.toReal_ofReal (mul_nonneg hc hnn_ν)] at hto

/-- **Theorem 2A (General-Space PureDP → Uniform Expected-Loss Stability):**
For ANY measurable spaces `Z, Θ` (zero `[Fintype]`), any `ε_dp`-pure-DP Markov kernel `K` with
`[0, B]`-bounded measurable loss induces a `B * (exp ε_dp - 1)`-uniformly loss-stable expected-loss
functional `(S, z) ↦ ∫ θ, loss θ z ∂(K S)`. -/
theorem pureDPKernel_implies_uniformLossStable
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) {B ε_dp : ℝ}
    (hε : 0 ≤ ε_dp)
    (hmeas : ∀ z : Z, Measurable (fun θ : Θ => loss θ z))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDPKernel K ε_dp) :
    UniformLossStable (fun S => K S) (fun (μ : Measure Θ) (z : Z) => ∫ θ, loss θ z ∂μ)
      (B * (Real.exp ε_dp - 1)) := by
  have hone_le_exp : 1 ≤ Real.exp ε_dp := Real.one_le_exp hε
  have hexp_sub_nn : 0 ≤ Real.exp ε_dp - 1 := sub_nonneg.mpr hone_le_exp
  have hdir : ∀ (S : Fin n → Z) (i : Fin n) (z' z : Z),
      (∫ θ, loss θ z ∂(K S)) - (∫ θ, loss θ z ∂(K (Function.update S i z'))) ≤
        B * (Real.exp ε_dp - 1) := by
    intro S i z' z
    have hmul := integral_le_of_measure_le_smul (K S) (K (Function.update S i z'))
      (Real.exp_pos ε_dp).le (hdp S i z') (hmeas z) (fun θ => hbound θ z)
    have hleB : ∫ θ, loss θ z ∂(K (Function.update S i z')) ≤ B := by
      have hint : Integrable (fun θ => loss θ z) (K (Function.update S i z')) :=
        Integrable.of_bound (hmeas z).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound θ z).1]; exact (hbound θ z).2)
      have hmono := integral_mono hint (integrable_const B) (fun θ => (hbound θ z).2)
      simpa [Measure.real, measure_univ] using hmono
    calc
      (∫ θ, loss θ z ∂(K S)) - (∫ θ, loss θ z ∂(K (Function.update S i z')))
          ≤ (Real.exp ε_dp - 1) * ∫ θ, loss θ z ∂(K (Function.update S i z')) := by linarith
      _ ≤ (Real.exp ε_dp - 1) * B := mul_le_mul_of_nonneg_left hleB hexp_sub_nn
      _ = B * (Real.exp ε_dp - 1) := mul_comm _ _
  intro S i z' z
  rw [abs_le]
  constructor
  · have hrev := hdir (Function.update S i z') i (S i) z
    rw [Function.update_idem, Function.update_eq_self] at hrev
    linarith
  · exact hdir S i z' z

/-- Helper: measurability of the kernel-averaged loss `(S, z) ↦ ∫ θ, loss θ z ∂(K S)` when `loss`
is jointly measurable on `Θ × Z`. -/
private lemma measurable_kernel_expected_loss
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) (hmeas : Measurable (Function.uncurry loss)) :
    Measurable (fun p : (Fin n → Z) × Z => ∫ θ, loss θ p.2 ∂(K p.1)) := by
  let K' : Kernel ((Fin n → Z) × Z) Θ := K.comap Prod.fst measurable_fst
  have : IsMarkovKernel K' := by unfold K'; infer_instance
  have hf : StronglyMeasurable (fun q : ((Fin n → Z) × Z) × Θ => loss q.2 q.1.2) :=
    (hmeas.comp (measurable_snd.prodMk (measurable_fst.snd))).stronglyMeasurable
  have hsm := hf.integral_kernel_prod_right' (κ := K')
  simpa [K', Kernel.comap_apply] using hsm.measurable

/-- **Theorem 2B (General Measure-Theoretic Pure-DP Expected Generalization Gap):**
For ANY measurable spaces `Z` and `Θ` (zero `[Fintype]`), ANY probability measure `P` on `Z`,
`n ≥ 1`, jointly measurable `[0, B]`-bounded `loss`, and any `ε_dp`-pure-DP Markov kernel learner
`K : Kernel (Fin n → Z) Θ`,
`|∫ S, (∫ θ, (risk P loss θ - empRisk loss S θ) ∂(K S)) ∂(sampleLaw P n)| ≤ B * (exp ε_dp - 1)`. -/
theorem pureDPKernel_expected_genGap_le_general
    {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) {B ε_dp : ℝ}
    (hε : 0 ≤ ε_dp)
    (hmeas : Measurable (Function.uncurry loss))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDPKernel K ε_dp) :
    |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
          StatLean.StatisticalLearning.empRisk loss S θ) ∂(K S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤
      B * (Real.exp ε_dp - 1) := by
  let Lrand : Measure Θ → Z → ℝ := fun μ z => ∫ θ, loss θ z ∂μ
  have hmeas_z : ∀ z : Z, Measurable (fun θ : Θ => loss θ z) := fun z =>
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hstab := pureDPKernel_implies_uniformLossStable K loss hε hmeas_z hbound hdp
  have hmeas_prod : Measurable (fun p : (Fin n → Z) × Z => Lrand (K p.1) p.2) :=
    measurable_kernel_expected_loss K loss hmeas
  have hLrand_bound : ∀ S z, |Lrand (K S) z| ≤ B := by
    intro S z
    have hnorm := norm_integral_le_of_norm_le_const (μ := K S) (C := B)
      (f := fun θ => loss θ z)
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound θ z).1]; exact (hbound θ z).2)
    simpa [Lrand, Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  have hprod_int : Integrable (fun p : (Fin n → Z) × Z => Lrand (K p.1) p.2)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P) :=
    Integrable.of_bound hmeas_prod.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hLrand_bound p.1 p.2)
  have hemp_int : ∀ i : Fin n, Integrable (fun S : Fin n → Z => Lrand (K S) (S i))
      (StatLean.StatisticalLearning.sampleLaw P n) := by
    intro i
    have hmi : Measurable (fun S : Fin n → Z => Lrand (K S) (S i)) :=
      hmeas_prod.comp (measurable_id.prodMk (measurable_pi_apply i))
    exact Integrable.of_bound hmi.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S => by rw [Real.norm_eq_abs]; exact hLrand_bound S (S i))
  have hgen := uniformStability_expected_genGap_le_general hn P (fun S => K S) Lrand hstab
    hprod_int hemp_int
  have hpointwise : ∀ S : Fin n → Z,
      (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
          StatLean.StatisticalLearning.empRisk loss S θ) ∂(K S)) =
        StatLean.StatisticalLearning.risk P Lrand (K S) -
          StatLean.StatisticalLearning.empRisk Lrand S (K S) := by
    intro S
    have hint_joint : Integrable (Function.uncurry loss) ((K S).prod P) :=
      Integrable.of_bound hmeas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun p => by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_of_nonneg (hbound p.1 p.2).1]; exact (hbound p.1 p.2).2)
    have hint_risk_θ : Integrable (fun θ => StatLean.StatisticalLearning.risk P loss θ) (K S) := by
      simpa [StatLean.StatisticalLearning.risk] using hint_joint.integral_prod_left
    have hint_emp_θ :
        Integrable (fun θ => StatLean.StatisticalLearning.empRisk loss S θ) (K S) := by
      unfold StatLean.StatisticalLearning.empRisk
      refine (integrable_finsetSum Finset.univ fun i _ => ?_).const_mul (n : ℝ)⁻¹
      exact Integrable.of_bound (hmeas_z (S i)).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbound θ (S i)).1]; exact (hbound θ (S i)).2)
    rw [integral_sub hint_risk_θ hint_emp_θ]
    have hfub_risk :
        ∫ θ, StatLean.StatisticalLearning.risk P loss θ ∂(K S) =
          StatLean.StatisticalLearning.risk P Lrand (K S) := by
      unfold StatLean.StatisticalLearning.risk Lrand
      exact integral_integral_swap hint_joint
    have hfub_emp :
        ∫ θ, StatLean.StatisticalLearning.empRisk loss S θ ∂(K S) =
          StatLean.StatisticalLearning.empRisk Lrand S (K S) := by
      unfold StatLean.StatisticalLearning.empRisk Lrand
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
        Integrable.of_bound (hmeas_z (S i)).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound θ (S i)).1]; exact (hbound θ (S i)).2)]
    rw [hfub_risk, hfub_emp]
  simpa only [hpointwise] using hgen

private lemma exp_sub_one_le_two_mul_local {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

/-- **Theorem 2C (Linear Small-`ε_dp` Pure-DP Generalization Bound on Arbitrary Measurable Spaces):**
For `0 ≤ ε_dp ≤ 1`, `pureDPKernel_expected_genGap_le_general` sharpens to `2 * B * ε_dp`. -/
theorem pureDPKernel_expected_genGap_le_linear_general
    {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Z) [IsProbabilityMeasure P]
    (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) {B ε_dp : ℝ}
    (hε0 : 0 ≤ ε_dp) (hε1 : ε_dp ≤ 1)
    (hmeas : Measurable (Function.uncurry loss))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDPKernel K ε_dp) :
    |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk P loss θ -
          StatLean.StatisticalLearning.empRisk loss S θ) ∂(K S))
        ∂(StatLean.StatisticalLearning.sampleLaw P n)| ≤
      2 * B * ε_dp := by
  obtain ⟨z₀, _⟩ := nonempty_of_measure_ne_zero (μ := P) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (μ := K (fun _ => z₀)) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B := le_trans (hbound θ₀ z₀).1 (hbound θ₀ z₀).2
  calc
    _ ≤ B * (Real.exp ε_dp - 1) :=
          pureDPKernel_expected_genGap_le_general hn P K loss hε0 hmeas hbound hdp
    _ ≤ B * (2 * ε_dp) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le_two_mul_local hε0 hε1) hB0
    _ = 2 * B * ε_dp := by ring

end GeneralPureDP

/-! ## Section 3: General-Space Maximal Coupling, Hybrid Telescoping & Trained-Learner `NearTransfer` -/

section GeneralTrainedLearnerTransfer

/-- Coordinate projections from a coupled `n`-sample `Fin n → Z × Z` to the two datasets. -/
def projDataset₁ {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) : Fin n → Z := fun i => (f i).1
def projDataset₂ {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) : Fin n → Z := fun i => (f i).2

/-- Hybrid dataset interpolating from `projDataset₁ f` (at `k = 0`) to `projDataset₂ f`
(at `k = n`), replacing one coupled coordinate at each step. -/
def hybridDataset {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) (k : ℕ) : Fin n → Z :=
  fun i => if i.val < k then (f i).2 else (f i).1

private lemma measurable_projDataset₁ {n : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (projDataset₁ (n := n) (Z := Z)) :=
  Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_projDataset₂ {n : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (projDataset₂ (n := n) (Z := Z)) :=
  Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)

private lemma measurable_hybridDataset {n : ℕ} {Z : Type*} [MeasurableSpace Z] (k : ℕ) :
    Measurable (fun f : Fin n → Z × Z => hybridDataset f k) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i.val < k
  · simp only [hybridDataset, hi, ↓reduceIte]
    exact measurable_snd.comp (measurable_pi_apply i)
  · simp only [hybridDataset, hi, ↓reduceIte]
    exact measurable_fst.comp (measurable_pi_apply i)

private lemma hybridDataset_zero {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) :
    hybridDataset f 0 = projDataset₁ f := by
  funext i; simp [hybridDataset, projDataset₁]

private lemma hybridDataset_n {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) :
    hybridDataset f n = projDataset₂ f := by
  funext i; simp [hybridDataset, projDataset₂, i.isLt]

private lemma hybridDataset_succ_eq_update {n : ℕ} {Z : Type*}
    (f : Fin n → Z × Z) (k : Fin n) :
    hybridDataset f (k.val + 1) = Function.update (hybridDataset f k.val) k (f k).2 := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [hybridDataset]
  · rw [Function.update_of_ne hj]
    have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
    simp only [hybridDataset]
    by_cases hlt : j.val < k.val
    · have hlt' : j.val < k.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hlt' : ¬ j.val < k.val + 1 := by omega
      simp [hlt, hlt']

private lemma hybridDataset_self_eq_fst {n : ℕ} {Z : Type*}
    (f : Fin n → Z × Z) (k : Fin n) :
    hybridDataset f k.val k = (f k).1 := by
  simp [hybridDataset]

/-- The first and second dataset projections of the `n`-fold product coupling `Measure.pi (fun _ => γ)`
have exact marginals `sampleLaw ρ n` and `sampleLaw ρ' n`. -/
theorem measurePreserving_productCoupling_marginals {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ρ ρ' : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    {γ : Measure (Z × Z)} (hγ : Probability.IsCoupling ρ ρ' γ) :
    MeasurePreserving (projDataset₁ (n := n) (Z := Z))
        (Measure.pi fun _ : Fin n => γ) (StatLean.StatisticalLearning.sampleLaw ρ n) ∧
    MeasurePreserving (projDataset₂ (n := n) (Z := Z))
        (Measure.pi fun _ : Fin n => γ) (StatLean.StatisticalLearning.sampleLaw ρ' n) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : MeasurePreserving Prod.fst γ ρ := ⟨measurable_fst, hγ.1⟩
  have h2 : MeasurePreserving Prod.snd γ ρ' := ⟨measurable_snd, hγ.2⟩
  exact ⟨measurePreserving_pi (fun _ : Fin n => γ) (fun _ : Fin n => ρ) (fun _ => h1),
    measurePreserving_pi (fun _ : Fin n => γ) (fun _ : Fin n => ρ') (fun _ => h2)⟩

/-- **General-Space Hahn Maximal Coupling Decomposition:**
For ANY measurable space `Z` and ANY probability measures `ρ, ρ' : Measure Z`, there exists an
explicit coupling `γ = m.map diag + γ_off` such that:
1. `Probability.IsCoupling ρ ρ' γ`,
2. `γ_off Set.univ = tvDist ρ ρ'`, and
3. For every measurable function `g : Z × Z → ℝ` vanishing on the diagonal (`∀ z, g (z, z) = 0`)
   and bounded by `|g p| ≤ C` (`0 ≤ C`), `∫ p, |g p| ∂γ ≤ C * (tvDist ρ ρ').toReal`.
Crucially, this requires ZERO `[Fintype Z]` and ZERO measurability of the diagonal! -/
theorem exists_maximal_tv_coupling_decomp {Z : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    ∃ γ : Measure (Z × Z),
      Probability.IsCoupling ρ ρ' γ ∧
      ∀ (g : Z × Z → ℝ) (C : ℝ), 0 ≤ C → Measurable g →
        (∀ z : Z, g (z, z) = 0) → (∀ p : Z × Z, |g p| ≤ C) →
        ∫ p, |g p| ∂γ ≤ C * (Probability.tvDist ρ ρ').toReal := by
  by_cases htv : Probability.tvDist ρ ρ' = 0
  · have hρ : ρ = ρ' := (Probability.tvDist_eq_zero_iff ρ ρ').mp htv
    subst hρ
    refine ⟨ρ.map (fun z => (z, z)), Probability.isCoupling_diag ρ, ?_⟩
    intro g C _ hmeas hdiag _
    have hdiag_meas : Measurable (fun z : Z => (z, z)) := measurable_id.prodMk measurable_id
    rw [integral_map hdiag_meas.aemeasurable
      (f := fun p : Z × Z => |g p|) (continuous_abs.measurable.comp hmeas).aestronglyMeasurable]
    simp [hdiag]
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition ρ ρ'
    let m : Measure Z := ρ.restrict s + ρ'.restrict sᶜ
    have hm_le_ρ : m ≤ ρ := by
      calc ρ.restrict s + ρ'.restrict sᶜ
          ≤ ρ.restrict s + ρ.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
        _ = ρ := Measure.restrict_add_restrict_compl hs.measurableSet
    have hm_le_ρ' : m ≤ ρ' := by
      calc ρ.restrict s + ρ'.restrict sᶜ
          ≤ ρ'.restrict s + ρ'.restrict sᶜ := add_le_add hs.le_on le_rfl
        _ = ρ' := Measure.restrict_add_restrict_compl hs.measurableSet
    have : IsFiniteMeasure m := isFiniteMeasure_of_le ρ hm_le_ρ
    let μ' : Measure Z := ρ - m
    let ν' : Measure Z := ρ' - m
    have : IsFiniteMeasure μ' := isFiniteMeasure_of_le ρ Measure.sub_le
    have : IsFiniteMeasure ν' := isFiniteMeasure_of_le ρ' Measure.sub_le
    have hρ_decomp : m + μ' = ρ := by
      ext A hA
      rw [Measure.add_apply, Measure.sub_apply hA hm_le_ρ, add_tsub_cancel_of_le (hm_le_ρ A)]
    have hρ'_decomp : m + ν' = ρ' := by
      ext A hA
      rw [Measure.add_apply, Measure.sub_apply hA hm_le_ρ', add_tsub_cancel_of_le (hm_le_ρ' A)]
    have ht_eq : μ' Set.univ = Probability.tvDist ρ ρ' := by
      have h2 := Probability.two_mul_tvDist_eq_etvDist ρ ρ' (by simp)
      rw [hs.etvDist_eq] at h2
      have hle_s : ρ s ≤ ρ' s := by
        have h := hs.le_on s
        rwa [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet,
          Set.inter_self] at h
      have hge_sc : ρ' sᶜ ≤ ρ sᶜ := by
        have h := hs.ge_on_compl sᶜ
        rwa [Measure.restrict_apply hs.measurableSet.compl,
          Measure.restrict_apply hs.measurableSet.compl, Set.inter_self] at h
      have hsub_eq : ρ' s - ρ s = ρ sᶜ - ρ' sᶜ := by
        have h1 : ρ s + ρ sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
        have h2' : ρ' s + ρ' sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
        have hreal : (ρ' s).toReal - (ρ s).toReal = (ρ sᶜ).toReal - (ρ' sᶜ).toReal := by
          have hr1 := congrArg ENNReal.toReal h1
          have hr2 := congrArg ENNReal.toReal h2'
          rw [ENNReal.toReal_add (measure_ne_top ρ s) (measure_ne_top ρ sᶜ), ENNReal.toReal_one] at hr1
          rw [ENNReal.toReal_add (measure_ne_top ρ' s) (measure_ne_top ρ' sᶜ), ENNReal.toReal_one] at hr2
          linarith
        rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ρ' s)),
          ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ρ sᶜ)),
          ENNReal.toReal_sub_of_le hle_s (measure_ne_top ρ' s),
          ENNReal.toReal_sub_of_le hge_sc (measure_ne_top ρ sᶜ), hreal]
      rw [← hsub_eq, ← two_mul] at h2
      have htv_eq : Probability.tvDist ρ ρ' = ρ' s - ρ s :=
        (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h2
      rw [htv_eq, Measure.sub_apply MeasurableSet.univ hm_le_ρ]
      simp only [m, Measure.add_apply, Measure.restrict_apply_univ, measure_univ]
      have hρ'1 : ρ' s + ρ' sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
      have hreal : (1 : ℝ) - ((ρ s).toReal + (ρ' sᶜ).toReal) = (ρ' s).toReal - (ρ s).toReal := by
        have hr := congrArg ENNReal.toReal hρ'1
        rw [ENNReal.toReal_add (measure_ne_top ρ' s) (measure_ne_top ρ' sᶜ), ENNReal.toReal_one] at hr
        linarith
      have hm_le1 : ρ s + ρ' sᶜ ≤ 1 := by
        simpa [m, Measure.add_apply, Measure.restrict_apply_univ, measure_univ] using hm_le_ρ Set.univ
      rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ρ' s)),
        ENNReal.toReal_sub_of_le hm_le1 ENNReal.one_ne_top,
        ENNReal.toReal_add (measure_ne_top ρ s) (measure_ne_top ρ' sᶜ),
        ENNReal.toReal_one,
        ENNReal.toReal_sub_of_le hle_s (measure_ne_top ρ' s), hreal]
    have ht_eq' : ν' Set.univ = Probability.tvDist ρ ρ' := by
      have h1 : m Set.univ + μ' Set.univ = 1 := by
        rw [← Measure.add_apply, hρ_decomp, measure_univ]
      have h2 : m Set.univ + ν' Set.univ = 1 := by
        rw [← Measure.add_apply, hρ'_decomp, measure_univ]
      have heq : μ' Set.univ = ν' Set.univ :=
        (ENNReal.add_right_inj (measure_ne_top m Set.univ)).mp (h1.trans h2.symm)
      rw [← heq, ht_eq]
    set t : ℝ≥0∞ := Probability.tvDist ρ ρ'
    have ht_ne_top : t ≠ ⊤ := Probability.tvDist_ne_top ρ ρ'
    let γ_diag : Measure (Z × Z) := m.map (fun z => (z, z))
    let γ_off : Measure (Z × Z) := t⁻¹ • (μ'.prod ν')
    let γ : Measure (Z × Z) := γ_diag + γ_off
    have hdiag_meas : Measurable (fun z : Z => (z, z)) := measurable_id.prodMk measurable_id
    have hγ_coup : Probability.IsCoupling ρ ρ' γ := by
      constructor
      · simp only [γ, γ_diag, γ_off, Measure.map_add _ _ measurable_fst]
        rw [Measure.map_map measurable_fst hdiag_meas]
        have hid : (Prod.fst ∘ fun z : Z => (z, z)) = id := rfl
        rw [hid, Measure.map_id]
        have hfst : (t⁻¹ • (μ'.prod ν')).map Prod.fst = t⁻¹ • (ν' Set.univ • μ') := by
          ext A hA
          rw [Measure.map_apply measurable_fst hA, Measure.smul_apply, Measure.smul_apply,
            Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Z) := by ext p; simp
          rw [hpre, Measure.prod_prod, mul_comm (μ' A)]
        rw [hfst, ht_eq', smul_smul, ENNReal.inv_mul_cancel htv ht_ne_top, one_smul, hρ_decomp]
      · simp only [γ, γ_diag, γ_off, Measure.map_add _ _ measurable_snd]
        rw [Measure.map_map measurable_snd hdiag_meas]
        have hid : (Prod.snd ∘ fun z : Z => (z, z)) = id := rfl
        rw [hid, Measure.map_id]
        have hsnd : (t⁻¹ • (μ'.prod ν')).map Prod.snd = t⁻¹ • (μ' Set.univ • ν') := by
          ext A hA
          rw [Measure.map_apply measurable_snd hA, Measure.smul_apply, Measure.smul_apply,
            Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hpre : Prod.snd ⁻¹' A = (Set.univ : Set Z) ×ˢ A := by ext p; simp
          rw [hpre, Measure.prod_prod]
        rw [hsnd, ht_eq, smul_smul, ENNReal.inv_mul_cancel htv ht_ne_top, one_smul, hρ'_decomp]
    have hoff_univ : γ_off Set.univ = t := by
      simp only [γ_off, Measure.smul_apply, smul_eq_mul]
      rw [← Set.univ_prod_univ, Measure.prod_prod, ht_eq, ht_eq', ← mul_assoc,
        ENNReal.inv_mul_cancel htv ht_ne_top, one_mul]
    have : IsFiniteMeasure γ_diag := by
      unfold γ_diag
      exact Measure.isFiniteMeasure_map m (fun z => (z, z))
    have : IsFiniteMeasure γ_off := ⟨by rw [hoff_univ]; exact lt_top_iff_ne_top.mpr ht_ne_top⟩
    refine ⟨γ, hγ_coup, ?_⟩
    intro g C hC hmeas hdiag hbdd
    have hint_diag : Integrable (fun p : Z × Z => |g p|) γ_diag :=
      Integrable.of_bound (continuous_abs.measurable.comp hmeas).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_abs]; exact hbdd p)
    have hint_off : Integrable (fun p : Z × Z => |g p|) γ_off :=
      Integrable.of_bound (continuous_abs.measurable.comp hmeas).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_abs]; exact hbdd p)
    rw [show γ = γ_diag + γ_off from rfl, integral_add_measure hint_diag hint_off]
    have h1 : ∫ p, |g p| ∂γ_diag = 0 := by
      unfold γ_diag
      rw [integral_map hdiag_meas.aemeasurable
        (f := fun p : Z × Z => |g p|) (continuous_abs.measurable.comp hmeas).aestronglyMeasurable]
      simp [hdiag]
    have h2 : ∫ p, |g p| ∂γ_off ≤ C * t.toReal := by
      have hmono := integral_mono hint_off (integrable_const C) (fun p => hbdd p)
      rw [integral_const, smul_eq_mul, Measure.real, hoff_univ, mul_comm] at hmono
      exact hmono
    rw [h1, zero_add]
    exact h2

/-- Coordinate-splitting Fubini identity on `Measure.pi (fun _ : Fin (m + 1) => γ)`:
for any bounded measurable `h : (Fin (m + 1) → α) → ℝ` and coordinate `k : Fin (m + 1)`,
`∫ f, h f ∂(Measure.pi fun _ => γ) = ∫ p, (∫ rest, h (Fin.insertNth k p rest) ∂(Measure.pi fun _ => γ)) ∂γ`. -/
private lemma integral_pi_split_coord {m : ℕ} {α : Type*} [MeasurableSpace α]
    (γ : Measure α) [IsProbabilityMeasure γ] (k : Fin (m + 1))
    (h : (Fin (m + 1) → α) → ℝ) {C : ℝ} (hmeas : Measurable h) (hbdd : ∀ f, |h f| ≤ C) :
    ∫ f : Fin (m + 1) → α, h f ∂(Measure.pi fun _ : Fin (m + 1) => γ) =
      ∫ p : α, (∫ rest : Fin m → α, h (k.insertNth p rest) ∂(Measure.pi fun _ : Fin m => γ)) ∂γ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => γ)
      (γ.prod (Measure.pi fun _ : Fin m => γ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) k
  have hmp_symm : MeasurePreserving e.symm
      (γ.prod (Measure.pi fun _ : Fin m => γ))
      (Measure.pi fun _ : Fin (m + 1) => γ) := hmp.symm e
  have hcomp := hmp_symm.integral_comp' (g := h)
  rw [← hcomp]
  have hint_prod : Integrable (fun q : α × (Fin m → α) => h (e.symm q))
      (γ.prod (Measure.pi fun _ : Fin m => γ)) :=
    Integrable.of_bound (hmeas.comp e.symm.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hbdd (e.symm q))
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
  rfl

/-- Helper: general-space hybrid telescoping bound on the training-distribution shift using the
Hahn maximal coupling. -/
private lemma trained_shift_le_of_uniformStability_tv
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β) :
    |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (n : ℝ) * β * (Probability.tvDist ρ ρ').toReal := by
  cases n with
  | zero =>
    have hconst : ∀ S S' : Fin 0 → Z, S = S' := fun S S' => funext fun i => Fin.elim0 i
    let S₀ : Fin 0 → Z := fun i => Fin.elim0 i
    have h1 : (fun S' : Fin 0 → Z => StatLean.StatisticalLearning.risk ρ loss (A S')) =
        fun _ => StatLean.StatisticalLearning.risk ρ loss (A S₀) :=
      funext fun S' => by rw [hconst S' S₀]
    rw [h1, integral_const, integral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
      measure_univ, measure_univ, sub_self, abs_zero]
    simp
  | succ m =>
    obtain ⟨γ, hγ, hγ_diag⟩ := exists_maximal_tv_coupling_decomp ρ ρ'
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    obtain ⟨hmp₁, hmp₂⟩ := measurePreserving_productCoupling_marginals (n := m + 1) hγ
    let Γ : Measure (Fin (m + 1) → Z × Z) := Measure.pi fun _ : Fin (m + 1) => γ
    have : IsProbabilityMeasure Γ := inferInstance
    let R : (Fin (m + 1) → Z) → ℝ := fun S => StatLean.StatisticalLearning.risk ρ loss (A S)
    have hR_meas : Measurable R := by
      have hsm := hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ)
      simpa [R, StatLean.StatisticalLearning.risk] using hsm.measurable
    have hR_bdd : ∀ S, |R S| ≤ B := by
      intro S
      have hnorm := norm_integral_le_of_norm_le_const (μ := ρ) (C := B) (f := fun z => loss (A S) z)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbound (A S) z).1]; exact (hbound (A S) z).2)
      simpa [R, StatLean.StatisticalLearning.risk, Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
    have hR_stab : ∀ (S : Fin (m + 1) → Z) (k : Fin (m + 1)) (z' : Z),
        |R (Function.update S k z') - R S| ≤ β := by
      intro S k z'
      have hint1 : Integrable (fun z => loss (A (Function.update S k z')) z) ρ :=
        Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound _ z).1]; exact (hbound _ z).2)
      have hint2 : Integrable (fun z => loss (A S) z) ρ :=
        Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound _ z).1]; exact (hbound _ z).2)
      have hsub : R (Function.update S k z') - R S =
          ∫ z, (loss (A (Function.update S k z')) z - loss (A S) z) ∂ρ :=
        (integral_sub hint1 hint2).symm
      rw [hsub]
      have hnorm := norm_integral_le_of_norm_le_const (μ := ρ) (C := β)
        (f := fun z => loss (A (Function.update S k z')) z - loss (A S) z)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hstab S k z' z)
      simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
    have hleft : ∫ S', R S' ∂(StatLean.StatisticalLearning.sampleLaw ρ' (m + 1)) =
        ∫ f, R (projDataset₂ f) ∂Γ := by
      rw [← hmp₂.map_eq, integral_map measurable_projDataset₂.aemeasurable hR_meas.aestronglyMeasurable]
    have hright : ∫ S, R S ∂(StatLean.StatisticalLearning.sampleLaw ρ (m + 1)) =
        ∫ f, R (projDataset₁ f) ∂Γ := by
      rw [← hmp₁.map_eq, integral_map measurable_projDataset₁.aemeasurable hR_meas.aestronglyMeasurable]
    have hint_R2 : Integrable (fun f => R (projDataset₂ f)) Γ :=
      Integrable.of_bound (hR_meas.comp measurable_projDataset₂).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact hR_bdd _)
    have hint_R1 : Integrable (fun f => R (projDataset₁ f)) Γ :=
      Integrable.of_bound (hR_meas.comp measurable_projDataset₁).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact hR_bdd _)
    let Δ : Fin (m + 1) → (Fin (m + 1) → Z × Z) → ℝ :=
      fun k f => R (hybridDataset f (k.val + 1)) - R (hybridDataset f k.val)
    have hΔ_meas : ∀ k : Fin (m + 1), Measurable (Δ k) := fun k =>
      (hR_meas.comp (measurable_hybridDataset (k.val + 1))).sub
        (hR_meas.comp (measurable_hybridDataset k.val))
    have hΔ_bdd : ∀ k f, |Δ k f| ≤ β := by
      intro k f
      dsimp only [Δ]
      rw [hybridDataset_succ_eq_update f k]
      exact hR_stab (hybridDataset f k.val) k (f k).2
    have hΔ_int : ∀ k : Fin (m + 1), Integrable (Δ k) Γ := fun k =>
      Integrable.of_bound (hΔ_meas k).aestronglyMeasurable β
        (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact hΔ_bdd k f)
    have htelescope : ∀ f : Fin (m + 1) → Z × Z,
        R (projDataset₂ f) - R (projDataset₁ f) = ∑ k : Fin (m + 1), Δ k f := by
      intro f
      have hsum : ∑ k : Fin (m + 1), Δ k f =
          ∑ i ∈ Finset.range (m + 1), (R (hybridDataset f (i + 1)) - R (hybridDataset f i)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => R (hybridDataset f (i + 1)) - R (hybridDataset f i))]
      rw [hsum, Finset.sum_range_sub (fun i => R (hybridDataset f i)) (m + 1),
        hybridDataset_n, hybridDataset_zero]
    have hstep_bound : ∀ k : Fin (m + 1),
        |∫ f, Δ k f ∂Γ| ≤ β * (Probability.tvDist ρ ρ').toReal := by
      intro k
      have habs : |∫ f, Δ k f ∂Γ| ≤ ∫ f, |Δ k f| ∂Γ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (Δ k)
      refine habs.trans ?_
      rw [integral_pi_split_coord γ k (fun f => |Δ k f|)
        (continuous_abs.measurable.comp (hΔ_meas k))
        (fun f => by rw [abs_abs]; exact hΔ_bdd k f)]
      let g : Z × Z → ℝ := fun p =>
        ∫ rest : Fin m → Z × Z, |Δ k (k.insertNth p rest)| ∂(Measure.pi fun _ : Fin m => γ)
      have hg_meas : Measurable g := by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Z × Z) k
        have hcomp_meas : Measurable (fun q : (Z × Z) × (Fin m → Z × Z) => |Δ k (e.symm q)|) :=
          (continuous_abs.measurable.comp (hΔ_meas k)).comp e.symm.measurable
        have hsm := hcomp_meas.stronglyMeasurable.integral_prod_right'
          (ν := Measure.pi fun _ : Fin m => γ)
        simpa [g, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using hsm.measurable
      have hg_diag : ∀ z : Z, g (z, z) = 0 := by
        intro z
        have hzero : ∀ rest : Fin m → Z × Z, |Δ k (k.insertNth (z, z) rest)| = 0 := by
          intro rest
          dsimp only [Δ]
          rw [hybridDataset_succ_eq_update (k.insertNth (z, z) rest) k]
          have hcur : hybridDataset (k.insertNth (z, z) rest) k.val k = z := by
            rw [hybridDataset_self_eq_fst]
            change (k.insertNth (α := fun _ : Fin (m + 1) => Z × Z) (z, z) rest k).1 = z
            rw [Fin.insertNth_apply_same]
          have hupd : (k.insertNth (α := fun _ : Fin (m + 1) => Z × Z) (z, z) rest k).2 = z := by
            rw [Fin.insertNth_apply_same]
          have hEq : (k.insertNth (α := fun _ : Fin (m + 1) => Z × Z) (z, z) rest k).2 =
              hybridDataset (k.insertNth (z, z) rest) k.val k := hupd.trans hcur.symm
          rw [hEq, Function.update_eq_self, sub_self, abs_zero]
        simp [g, hzero]
      have hg_bdd : ∀ p : Z × Z, |g p| ≤ β := by
        intro p
        have hnorm := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin m => γ)
          (C := β) (f := fun rest => |Δ k (k.insertNth p rest)|)
          (Filter.Eventually.of_forall fun rest => by
            rw [Real.norm_eq_abs, abs_abs]; exact hΔ_bdd k _)
        simpa [g, Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
      have hg_nn : ∀ p : Z × Z, g p = |g p| := fun p =>
        (abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)).symm
      calc
        ∫ p, g p ∂γ = ∫ p, |g p| ∂γ := integral_congr_ae (Filter.Eventually.of_forall hg_nn)
        _ ≤ β * (Probability.tvDist ρ ρ').toReal := hγ_diag g β hβ hg_meas hg_diag hg_bdd
    rw [hleft, hright, ← integral_sub hint_R2 hint_R1]
    have hsum_int : ∫ f, (R (projDataset₂ f) - R (projDataset₁ f)) ∂Γ =
        ∑ k : Fin (m + 1), ∫ f, Δ k f ∂Γ := by
      rw [← integral_finsetSum Finset.univ fun k _ => hΔ_int k]
      exact integral_congr_ae (Filter.Eventually.of_forall htelescope)
    rw [hsum_int]
    calc
      |∑ k : Fin (m + 1), ∫ f, Δ k f ∂Γ|
          ≤ ∑ k : Fin (m + 1), |∫ f, Δ k f ∂Γ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (m + 1), (β * (Probability.tvDist ρ ρ').toReal) :=
            Finset.sum_le_sum fun k _ => hstep_bound k
      _ = ((m + 1 : ℕ) : ℝ) * β * (Probability.tvDist ρ ρ').toReal := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Theorem 3A (General Measure-Theoretic Trained-Learner TV `NearTransfer` — Zero `[Fintype]`):**
For ANY measurable space `Z`, ANY two probability measures `ρ, ρ'`, ANY `[0, B]`-bounded jointly
measurable loss, and ANY `β`-uniformly loss-stable learner `A`,
`|∫ S', risk ρ' loss (A S') ∂(sampleLaw ρ' n) - ∫ S, risk ρ loss (A S) ∂(sampleLaw ρ n)| ≤
  (B + n * β) * (tvDist ρ ρ').toReal`. -/
theorem trained_learner_stability_tv_near_transfer_general
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β ε : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * ε := by
  obtain ⟨z₀, _⟩ := nonempty_of_measure_ne_zero (μ := ρ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B := le_trans (hbound (A (fun _ => z₀)) z₀).1 (hbound (A (fun _ => z₀)) z₀).2
  have hmeas_Rρ' : Measurable (fun S => StatLean.StatisticalLearning.risk ρ' loss (A S)) := by
    simpa [StatLean.StatisticalLearning.risk] using
      (hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ')).measurable
  have hmeas_Rρ : Measurable (fun S => StatLean.StatisticalLearning.risk ρ loss (A S)) := by
    simpa [StatLean.StatisticalLearning.risk] using
      (hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hR_bdd : ∀ (ν : Measure Z) [IsProbabilityMeasure ν] (S : Fin n → Z),
      |StatLean.StatisticalLearning.risk ν loss (A S)| ≤ B := by
    intro ν _ S
    have hnorm := norm_integral_le_of_norm_le_const (μ := ν) (C := B) (f := fun z => loss (A S) z)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound (A S) z).1]; exact (hbound (A S) z).2)
    simpa [StatLean.StatisticalLearning.risk, Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  have hint1 : Integrable (fun S' => StatLean.StatisticalLearning.risk ρ' loss (A S'))
      (StatLean.StatisticalLearning.sampleLaw ρ' n) :=
    Integrable.of_bound hmeas_Rρ'.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S' => by rw [Real.norm_eq_abs]; exact hR_bdd ρ' S')
  have hint2 : Integrable (fun S' => StatLean.StatisticalLearning.risk ρ loss (A S'))
      (StatLean.StatisticalLearning.sampleLaw ρ' n) :=
    Integrable.of_bound hmeas_Rρ.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S' => by rw [Real.norm_eq_abs]; exact hR_bdd ρ S')
  have heval_shift :
      |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| ≤
        B * (Probability.tvDist ρ ρ').toReal := by
    have hpt : ∀ S' : Fin n → Z,
        |StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S')| ≤
          B * (Probability.tvDist ρ ρ').toReal := by
      intro S'
      rw [Probability.tvDist_comm]
      exact abs_integral_sub_le_bound_mul_tvDist ρ' ρ
        (hmeas.comp (measurable_const.prodMk measurable_id)) (hbound (A S'))
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := StatLean.StatisticalLearning.sampleLaw ρ' n)
      (C := B * (Probability.tvDist ρ ρ').toReal)
      (f := fun S' => StatLean.StatisticalLearning.risk ρ' loss (A S') -
        StatLean.StatisticalLearning.risk ρ loss (A S'))
      (Filter.Eventually.of_forall fun S' => by rw [Real.norm_eq_abs]; exact hpt S')
    simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  have htrain_shift := trained_shift_le_of_uniformStability_tv ρ ρ' A loss hmeas hbound hstab hβ
  have hdecomp :
      (∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
      (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)) =
      (∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n))) := by
    rw [integral_sub hint1 hint2]
    ring
  rw [hdecomp]
  calc
    |(∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)))|
        ≤ |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
            StatLean.StatisticalLearning.risk ρ loss (A S'))
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| +
          |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
            ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| := abs_add_le _ _
    _ ≤ B * (Probability.tvDist ρ ρ').toReal + (n : ℝ) * β * (Probability.tvDist ρ ρ').toReal :=
          add_le_add heval_shift htrain_shift
    _ = (B + (n : ℝ) * β) * (Probability.tvDist ρ ρ').toReal := by ring
    _ ≤ (B + (n : ℝ) * β) * ε :=
          mul_le_mul_of_nonneg_left htv (add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg n) hβ))

/-- **Theorem 3B (Arbitrary-Coupling Trained-Learner `NearTransfer` on General Measurable Spaces):**
Given ANY coupling `π` of `ρ` and `ρ'` whose off-diagonal disagreement set `{p : Z × Z | p.1 ≠ p.2}`
is measurable with probability `≤ ENNReal.ofReal ε`, the total variation distance satisfies
`(tvDist ρ ρ').toReal ≤ ε` and hence any `β`-uniformly loss-stable learner transfers with penalty
`≤ (B + n * β) * ε`. -/
theorem trained_learner_coupling_near_transfer_general
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (π : Measure (Z × Z)) (hπ : Probability.IsCoupling ρ ρ' π)
    {B β ε : ℝ} (hε : 0 ≤ ε)
    (hdisagree : π {p : Z × Z | p.1 ≠ p.2} ≤ ENNReal.ofReal ε)
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ)
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * ε := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have htv_le : Probability.tvDist ρ ρ' ≤ ENNReal.ofReal ε := by
    refine iSup₂_le fun E hE => ?_
    set A : Set (Z × Z) := (Prod.fst : Z × Z → Z) ⁻¹' E
    set B : Set (Z × Z) := (Prod.snd : Z × Z → Z) ⁻¹' E
    have hE1 : ρ E = π A := by
      rw [← hπ.1, Measure.map_apply measurable_fst hE]
    have hE2 : ρ' E = π B := by
      rw [← hπ.2, Measure.map_apply measurable_snd hE]
    have hA_meas : MeasurableSet A := measurable_fst hE
    have hB_meas : MeasurableSet B := measurable_snd hE
    have hsub1 : A \ B ⊆ {p : Z × Z | p.1 ≠ p.2} := by
      intro p hp heq
      have h1 : p.1 ∈ E := hp.1
      have h2 : p.2 ∉ E := hp.2
      exact h2 (heq ▸ h1)
    have hsub2 : B \ A ⊆ {p : Z × Z | p.1 ≠ p.2} := by
      intro p hp heq
      have h1 : p.2 ∈ E := hp.1
      have h2 : p.1 ∉ E := hp.2
      exact h2 (heq.symm ▸ h1)
    have hdisj1 : Disjoint (A ∩ B) (A \ B) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hdisj2 : Disjoint (B ∩ A) (B \ A) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hdiff1 : (π A).toReal - (π B).toReal ≤ ε := by
      have h1 : π A = π (A ∩ B) + π (A \ B) := by
        rw [← measure_union hdisj1 (hA_meas.diff hB_meas), Set.inter_union_sdiff]
      have h2 : π (A ∩ B) ≤ π B := measure_mono Set.inter_subset_right
      have h3 : π (A \ B) ≤ ENNReal.ofReal ε := (measure_mono hsub1).trans hdisagree
      have hr1 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr1
      have hr2 := ENNReal.toReal_mono (measure_ne_top _ _) h2
      have hr3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
      rw [ENNReal.toReal_ofReal hε] at hr3
      linarith
    have hdiff2 : (π B).toReal - (π A).toReal ≤ ε := by
      have h1 : π B = π (B ∩ A) + π (B \ A) := by
        rw [← measure_union hdisj2 (hB_meas.diff hA_meas), Set.inter_union_sdiff]
      have h2 : π (B ∩ A) ≤ π A := measure_mono Set.inter_subset_right
      have h3 : π (B \ A) ≤ ENNReal.ofReal ε := (measure_mono hsub2).trans hdisagree
      have hr1 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr1
      have hr2 := ENNReal.toReal_mono (measure_ne_top _ _) h2
      have hr3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
      rw [ENNReal.toReal_ofReal hε] at hr3
      linarith
    rw [hE1, hE2]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, hdiff1⟩)
  have htv : (Probability.tvDist ρ ρ').toReal ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_le
    rwa [ENNReal.toReal_ofReal hε] at h
  exact trained_learner_stability_tv_near_transfer_general ρ ρ' A loss hmeas hbound hstab hβ htv

/-- **Theorem 3C (General-Space Product-Measure TV Subadditivity — Zero `[Fintype]`):**
For ANY measurable space `Z` and ANY probability measures `ρ, ρ'`,
`(tvDist (sampleLaw ρ n) (sampleLaw ρ' n)).toReal ≤ n * (tvDist ρ ρ').toReal`. -/
theorem tvDist_sampleLaw_le_general {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    (Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n)
      (StatLean.StatisticalLearning.sampleLaw ρ' n)).toReal ≤
      (n : ℝ) * (Probability.tvDist ρ ρ').toReal := by
  have hle : Probability.tvDist (StatLean.StatisticalLearning.sampleLaw ρ n)
      (StatLean.StatisticalLearning.sampleLaw ρ' n) ≤
      ENNReal.ofReal ((n : ℝ) * (Probability.tvDist ρ ρ').toReal) := by
    refine iSup₂_le fun E hE => ENNReal.ofReal_le_ofReal ?_
    let A : (Fin n → Z) → (Fin n → Z) := id
    let loss : (Fin n → Z) → Z → ℝ := fun S _ => if S ∈ E then (1 : ℝ) else 0
    have hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2) :=
      (measurable_const.ite (measurable_fst hE) measurable_const)
    have hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ 1 := by
      intro θ z; unfold loss; split_ifs <;> norm_num
    have hstab : UniformLossStable A loss 1 := by
      intro S i z' z
      unfold A loss
      simp only [id_eq]
      split_ifs <;> norm_num
    have hshift := trained_shift_le_of_uniformStability_tv ρ ρ' A loss hmeas hbound hstab zero_le_one
    have hrisk : ∀ (S : Fin n → Z), StatLean.StatisticalLearning.risk ρ loss (A S) =
        E.indicator (1 : (Fin n → Z) → ℝ) S := by
      intro S
      unfold StatLean.StatisticalLearning.risk A loss
      simp only [id_eq, integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
        one_mul, Set.indicator, Pi.one_apply]
    simp_rw [hrisk] at hshift
    rw [integral_indicator_one hE, integral_indicator_one hE, Measure.real, Measure.real,
      abs_sub_comm] at hshift
    simpa [mul_one] using hshift
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)] at hto

/-- **Theorem 3D (`n`-Independent Regularized ERM / Ridge Trained-Learner `NearTransfer` on
Arbitrary Measurable Spaces):**
When `β = C / (n * wd)` (`n ≥ 1`), the factor `n` cancels identically, giving `(B + C / wd) * ε`
on ANY measurable space `Z` (including continuous `ℝ^d × ℝ`). -/
theorem ridge_trained_learner_n_independent_near_transfer_general
    {n : ℕ} (hn : 1 ≤ n)
    {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B C wd ε : ℝ}
    (hC : 0 ≤ C) (hwd : 0 < wd)
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss (C / ((n : ℝ) * wd)))
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + C / wd) * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_nn : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
  have h := trained_learner_stability_tv_near_transfer_general ρ ρ' A loss hmeas hbound hstab
    hβ_nn htv
  have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hwd]
  rwa [hcancel] at h

/-- **Theorem 3E (KL-Pinsker Trained-Learner `NearTransfer` on Arbitrary Measurable Spaces):**
Combines `trained_learner_stability_tv_near_transfer_general` with `tvDist_toReal_le_sqrt_half_klDiv`. -/
theorem trained_learner_stability_kl_near_transfer_general
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) {B β : ℝ}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (hkl : InformationTheory.klDiv ρ ρ' ≠ ⊤) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * β) * Real.sqrt ((InformationTheory.klDiv ρ ρ').toReal / 2) :=
  trained_learner_stability_tv_near_transfer_general ρ ρ' A loss hmeas hbound hstab hβ
    (Probability.tvDist_toReal_le_sqrt_half_klDiv ρ ρ' hkl)

/-- **Theorem 3F (General-Space Deterministic-Task TV ≤ `Assumptions.taskDist` — Zero `[Fintype]`):**
For ANY measurable spaces `X, Y`, ANY probability measure `P` on `X`, and ANY measurable targets
`f, g : X → Y`, `tvDist (dataLaw P (deterministic f)) (dataLaw P (deterministic g)) ≤ taskDist P f g`. -/
theorem tvDist_deterministic_dataLaw_le_taskDist_general
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Probability.tvDist (dataLaw P (Kernel.deterministic f hf))
      (dataLaw P (Kernel.deterministic g hg)) ≤
      taskDist P f g := by
  have heval : ∀ (h : X → Y) (hh : Measurable h) (E : Set (X × Y)), MeasurableSet E →
      dataLaw P (Kernel.deterministic h hh) E = P {x : X | (x, h x) ∈ E} := by
    intro h hh E hE
    unfold dataLaw
    rw [Measure.compProd_apply hE]
    have hset_meas : MeasurableSet {x : X | (x, h x) ∈ E} :=
      (measurable_id.prodMk hh) hE
    have hpt : ∀ x : X,
        Kernel.deterministic h hh x (Prod.mk x ⁻¹' E) =
          ({x : X | (x, h x) ∈ E} : Set X).indicator 1 x := by
      intro x
      rw [Kernel.deterministic_apply' _ _ (measurable_prodMk_left hE)]
      by_cases hx : (x, h x) ∈ E <;> simp [Set.indicator, hx]
    simp_rw [hpt]
    exact lintegral_indicator_one hset_meas
  refine iSup₂_le fun E hE => ?_
  rw [heval f hf E hE, heval g hg E hE]
  set A : Set X := {x : X | (x, f x) ∈ E}
  set B : Set X := {x : X | (x, g x) ∈ E}
  have hA : MeasurableSet A := (measurable_id.prodMk hf) hE
  have hB : MeasurableSet B := (measurable_id.prodMk hg) hE
  have hsub1 : A \ B ⊆ {x : X | f x ≠ g x} := by
    intro x hx hfg
    have h1 : (x, f x) ∈ E := hx.1
    have h2 : (x, g x) ∉ E := hx.2
    rw [hfg] at h1
    exact h2 h1
  have hsub2 : B \ A ⊆ {x : X | f x ≠ g x} := by
    intro x hx hfg
    have h1 : (x, g x) ∈ E := hx.1
    have h2 : (x, f x) ∉ E := hx.2
    rw [← hfg] at h1
    exact h2 h1
  have hdisj1 : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hdisj2 : Disjoint (B ∩ A) (B \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have h1 : (P A).toReal - (P B).toReal ≤ (taskDist P f g).toReal := by
    have hsplit : P A = P (A ∩ B) + P (A \ B) := by
      rw [← measure_union hdisj1 (hA.diff hB), Set.inter_union_sdiff]
    have hle1 : P (A ∩ B) ≤ P B := measure_mono Set.inter_subset_right
    have hle2 : P (A \ B) ≤ taskDist P f g := measure_mono hsub1
    have hr := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hr
    have hr1 := ENNReal.toReal_mono (measure_ne_top P _) hle1
    have hr2 : (P (A \ B)).toReal ≤ (taskDist P f g).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) hle2
    linarith
  have h2 : (P B).toReal - (P A).toReal ≤ (taskDist P f g).toReal := by
    have hsplit : P B = P (B ∩ A) + P (B \ A) := by
      rw [← measure_union hdisj2 (hB.diff hA), Set.inter_union_sdiff]
    have hle1 : P (B ∩ A) ≤ P A := measure_mono Set.inter_subset_right
    have hle2 : P (B \ A) ≤ taskDist P f g := measure_mono hsub2
    have hr := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hr
    have hr1 := ENNReal.toReal_mono (measure_ne_top P _) hle1
    have hr2 : (P (B \ A)).toReal ≤ (taskDist P f g).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) hle2
    linarith
  calc
    ENNReal.ofReal |(P A).toReal - (P B).toReal|
        ≤ ENNReal.ofReal (taskDist P f g).toReal :=
          ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, h1⟩)
    _ = taskDist P f g := ENNReal.ofReal_toReal (measure_ne_top P _)

/-- **Theorem 3G (General-Space `Assumptions.taskDist` Trained-Learner `NearTransfer`):**
Works on ANY measurable spaces `X, Y` (zero `[Fintype]`). -/
theorem trained_learner_stability_taskDist_near_transfer_general
    {n : ℕ} {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P]
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (A : (Fin n → X × Y) → Θ) (loss : Θ → X × Y → ℝ) {B β ε : ℝ}
    (hε : 0 ≤ ε)
    (hmeas : Measurable (fun p : (Fin n → X × Y) × (X × Y) => loss (A p.1) p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hstab : UniformLossStable A loss β)
    (hβ : 0 ≤ β)
    (hdist : taskDist P f g ≤ ENNReal.ofReal ε) :
    |∫ S', StatLean.StatisticalLearning.risk (dataLaw P (Kernel.deterministic g hg)) loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw (dataLaw P (Kernel.deterministic g hg)) n) -
      ∫ S, StatLean.StatisticalLearning.risk (dataLaw P (Kernel.deterministic f hf)) loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw (dataLaw P (Kernel.deterministic f hf)) n)| ≤
      (B + (n : ℝ) * β) * ε := by
  have : IsProbabilityMeasure (dataLaw P (Kernel.deterministic f hf)) := by
    unfold dataLaw; infer_instance
  have : IsProbabilityMeasure (dataLaw P (Kernel.deterministic g hg)) := by
    unfold dataLaw; infer_instance
  have htv_enn := (tvDist_deterministic_dataLaw_le_taskDist_general P hf hg).trans hdist
  have htv : (Probability.tvDist (dataLaw P (Kernel.deterministic f hf))
      (dataLaw P (Kernel.deterministic g hg))).toReal ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htv_enn
    rwa [ENNReal.toReal_ofReal hε] at h
  exact trained_learner_stability_tv_near_transfer_general
    (dataLaw P (Kernel.deterministic f hf)) (dataLaw P (Kernel.deterministic g hg))
    A loss hmeas hbound hstab hβ htv

/-- **Theorem 3H (General-Space Pure-DP Trained-Learner `NearTransfer` — Zero `[Fintype]`):**
Composes `pureDPKernel_implies_uniformLossStable` with `trained_learner_stability_tv_near_transfer_general`
on arbitrary measurable spaces `Z, Θ`. -/
theorem pureDPKernel_trained_learner_near_transfer_general
    {n : ℕ} {Z Θ : Type*} [MeasurableSpace Z] [MeasurableSpace Θ]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (K : Kernel (Fin n → Z) Θ) [IsMarkovKernel K]
    (loss : Θ → Z → ℝ) {B ε_dp ε : ℝ}
    (hε : 0 ≤ ε_dp)
    (hmeas : Measurable (Function.uncurry loss))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hdp : PureDPKernel K ε_dp)
    (htv : (Probability.tvDist ρ ρ').toReal ≤ ε) :
    |∫ S', (∫ θ, StatLean.StatisticalLearning.risk ρ' loss θ ∂(K S'))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, (∫ θ, StatLean.StatisticalLearning.risk ρ loss θ ∂(K S))
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      (B + (n : ℝ) * (B * (Real.exp ε_dp - 1))) * ε := by
  obtain ⟨z₀, _⟩ := nonempty_of_measure_ne_zero (μ := ρ) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (μ := K (fun _ => z₀)) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hB0 : 0 ≤ B := le_trans (hbound θ₀ z₀).1 (hbound θ₀ z₀).2
  let Lrand : {μ : Measure Θ // IsProbabilityMeasure μ} → Z → ℝ :=
    fun μ z => ∫ θ, loss θ z ∂μ.1
  let Aprob : (Fin n → Z) → {μ : Measure Θ // IsProbabilityMeasure μ} :=
    fun S => ⟨K S, inferInstance⟩
  have hmeas_z : ∀ z : Z, Measurable (fun θ : Θ => loss θ z) := fun z =>
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hmeas_prod : Measurable (fun p : (Fin n → Z) × Z => Lrand (Aprob p.1) p.2) :=
    measurable_kernel_expected_loss K loss hmeas
  have hbound' : ∀ μ z, 0 ≤ Lrand μ z ∧ Lrand μ z ≤ B := by
    intro μ z
    have : IsProbabilityMeasure μ.1 := μ.2
    constructor
    · exact integral_nonneg fun θ => (hbound θ z).1
    · have hint : Integrable (fun θ => loss θ z) μ.1 :=
        Integrable.of_bound (hmeas_z z).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbound θ z).1]; exact (hbound θ z).2)
      have hmono := integral_mono hint (integrable_const B) (fun θ => (hbound θ z).2)
      simpa [Lrand, Measure.real, measure_univ] using hmono
  have hstab' : UniformLossStable Aprob Lrand (B * (Real.exp ε_dp - 1)) :=
    pureDPKernel_implies_uniformLossStable K loss hε hmeas_z hbound hdp
  have hβ_nn : 0 ≤ B * (Real.exp ε_dp - 1) :=
    mul_nonneg hB0 (sub_nonneg.mpr (Real.one_le_exp hε))
  have htr := trained_learner_stability_tv_near_transfer_general ρ ρ' Aprob Lrand hmeas_prod
    hbound' hstab' hβ_nn htv
  have hfub : ∀ (ν : Measure Z) [IsProbabilityMeasure ν] (S : Fin n → Z),
      StatLean.StatisticalLearning.risk ν Lrand (Aprob S) =
        ∫ θ, StatLean.StatisticalLearning.risk ν loss θ ∂(K S) := by
    intro ν _ S
    have hint_joint : Integrable (Function.uncurry loss) ((K S).prod ν) :=
      Integrable.of_bound hmeas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun p => by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_of_nonneg (hbound p.1 p.2).1]; exact (hbound p.1 p.2).2)
    unfold StatLean.StatisticalLearning.risk Lrand Aprob
    exact (integral_integral_swap hint_joint).symm
  simpa only [hfub ρ', hfub ρ] using htr

/-! ### Wasserstein `W₁` Trained-Learner `NearTransfer` on Continuous Metric Spaces -/

/-- **Metric-Lipschitz Algorithmic Stability:** replacing training example `S i` by `z'` changes
the loss of `A S` on any test point `z` by at most `β_W * dist (S i) z'`. This is the exact
stability property satisfied by continuous regularized ERM / ridge / GD on `ℝ^d` and allows
distribution-shift transfer under Wasserstein `W₁` even when `TV(ρ, ρ') = 1`. -/
def MetricLipschitzStable {n : ℕ} {Z Θ : Type*} [PseudoMetricSpace Z]
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ) (β_W : ℝ) : Prop :=
  ∀ (S : Fin n → Z) (i : Fin n) (z' z : Z),
    |loss (A S) z - loss (A (Function.update S i z')) z| ≤ β_W * dist (S i) z'

/-- **Theorem 3I (Wasserstein-`W₁` Trained-Learner `NearTransfer` on Borel Pseudometric Spaces):**
For ANY `[PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]` (covering continuous `ℝ^d × ℝ`),
ANY probability measures `ρ, ρ'` with finite `W₁(ρ, ρ')`, any `[0, B]`-bounded jointly measurable
loss that is `L_z`-Lipschitz in `z`, and any `β_W`-metric-Lipschitz-stable learner `A`:
`|∫ S', risk ρ' loss (A S') ∂(sampleLaw ρ' n) - ∫ S, risk ρ loss (A S) ∂(sampleLaw ρ n)| ≤
  (L_z + n * β_W) * (wasserstein1 ρ ρ').toReal`. -/
theorem trained_learner_wasserstein1_near_transfer
    {n : ℕ} {Z Θ : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ)
    {B β_W : ℝ} {L_z : ℝ≥0}
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hmeas_edist : Measurable (fun p : Z × Z => edist p.1 p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hlip : ∀ θ, LipschitzWith L_z (loss θ))
    (hmstab : MetricLipschitzStable A loss β_W)
    (hβW : 0 ≤ β_W)
    (hw_fin : Probability.wasserstein1 ρ ρ' ≠ ⊤) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((L_z : ℝ) + (n : ℝ) * β_W) * (Probability.wasserstein1 ρ ρ').toReal := by
  have hmeas_Rρ' : Measurable (fun S => StatLean.StatisticalLearning.risk ρ' loss (A S)) := by
    simpa [StatLean.StatisticalLearning.risk] using
      (hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ')).measurable
  have hmeas_Rρ : Measurable (fun S => StatLean.StatisticalLearning.risk ρ loss (A S)) := by
    simpa [StatLean.StatisticalLearning.risk] using
      (hmeas.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hR_bdd : ∀ (ν : Measure Z) [IsProbabilityMeasure ν] (S : Fin n → Z),
      |StatLean.StatisticalLearning.risk ν loss (A S)| ≤ B := by
    intro ν _ S
    have hnorm := norm_integral_le_of_norm_le_const (μ := ν) (C := B) (f := fun z => loss (A S) z)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound (A S) z).1]; exact (hbound (A S) z).2)
    simpa [StatLean.StatisticalLearning.risk, Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  have hint1 : Integrable (fun S' => StatLean.StatisticalLearning.risk ρ' loss (A S'))
      (StatLean.StatisticalLearning.sampleLaw ρ' n) :=
    Integrable.of_bound hmeas_Rρ'.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S' => by rw [Real.norm_eq_abs]; exact hR_bdd ρ' S')
  have hint2 : Integrable (fun S' => StatLean.StatisticalLearning.risk ρ loss (A S'))
      (StatLean.StatisticalLearning.sampleLaw ρ' n) :=
    Integrable.of_bound hmeas_Rρ.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S' => by rw [Real.norm_eq_abs]; exact hR_bdd ρ S')
  have heval_shift :
      |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| ≤
        (L_z : ℝ) * (Probability.wasserstein1 ρ ρ').toReal := by
    have hpt : ∀ S' : Fin n → Z,
        |StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S')| ≤
          (L_z : ℝ) * (Probability.wasserstein1 ρ ρ').toReal := by
      intro S'
      have hkr := Probability.abs_integral_sub_le_lipschitz_mul_wasserstein1_of_bounded
        ρ' ρ (hlip (A S')) (M := B) (fun z => by
          rw [abs_of_nonneg (hbound (A S') z).1]; exact (hbound (A S') z).2)
      rw [Probability.wasserstein1_comm] at hkr
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hw_fin) hkr
      rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
      exact hreal
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := StatLean.StatisticalLearning.sampleLaw ρ' n)
      (C := (L_z : ℝ) * (Probability.wasserstein1 ρ ρ').toReal)
      (f := fun S' => StatLean.StatisticalLearning.risk ρ' loss (A S') -
        StatLean.StatisticalLearning.risk ρ loss (A S'))
      (Filter.Eventually.of_forall fun S' => by rw [Real.norm_eq_abs]; exact hpt S')
    simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
  have htrain_enn :
      ENNReal.ofReal |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        ENNReal.ofReal ((n : ℝ) * β_W) * Probability.wasserstein1 ρ ρ' := by
    cases n with
    | zero =>
      have hconst : ∀ S S' : Fin 0 → Z, S = S' := fun S S' => funext fun i => Fin.elim0 i
      let S₀ : Fin 0 → Z := fun i => Fin.elim0 i
      have h1 : (fun S' : Fin 0 → Z => StatLean.StatisticalLearning.risk ρ loss (A S')) =
          fun _ => StatLean.StatisticalLearning.risk ρ loss (A S₀) :=
        funext fun S' => by rw [hconst S' S₀]
      rw [h1, integral_const, integral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
        measure_univ, measure_univ, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
    | succ m =>
      by_cases hβ0 : β_W = 0
      · subst hβ0
        have hstab0 : UniformLossStable A loss 0 := fun S i z' z => by
          simpa using hmstab S i z' z
        have h0 := trained_shift_le_of_uniformStability_tv ρ ρ' A loss hmeas hbound hstab0 le_rfl
        have hzero : |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' (m + 1)) -
            ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ (m + 1))| = 0 :=
          le_antisymm (by simpa using h0) (abs_nonneg _)
        rw [hzero, ENNReal.ofReal_zero]
        exact zero_le
      · have hβpos : 0 < β_W := lt_of_le_of_ne hβW (Ne.symm hβ0)
        have hcoeff_pos : 0 < ((m + 1 : ℕ) : ℝ) * β_W := mul_pos (by positivity) hβpos
        have hcoeff_ne0 : ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * β_W) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hcoeff_pos).ne'
        rw [Probability.wasserstein1,
          ENNReal.mul_iInf_of_ne hcoeff_ne0 ENNReal.ofReal_ne_top]
        refine le_iInf fun γ => ?_
        rw [ENNReal.mul_iInf_of_ne hcoeff_ne0 ENNReal.ofReal_ne_top]
        refine le_iInf fun hγ => ?_
        have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
        obtain ⟨hmp₁, hmp₂⟩ := measurePreserving_productCoupling_marginals (n := m + 1) hγ
        let Γ : Measure (Fin (m + 1) → Z × Z) := Measure.pi fun _ : Fin (m + 1) => γ
        have : IsProbabilityMeasure Γ := inferInstance
        let R : (Fin (m + 1) → Z) → ℝ := fun S => StatLean.StatisticalLearning.risk ρ loss (A S)
        have hR_mstab : ∀ (S : Fin (m + 1) → Z) (k : Fin (m + 1)) (z' : Z),
            |R (Function.update S k z') - R S| ≤ β_W * dist (S k) z' := by
          intro S k z'
          have hint_a : Integrable (fun z => loss (A (Function.update S k z')) z) ρ :=
            Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
              (Filter.Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hbound _ z).1]; exact (hbound _ z).2)
          have hint_b : Integrable (fun z => loss (A S) z) ρ :=
            Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
              (Filter.Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hbound _ z).1]; exact (hbound _ z).2)
          have hsub : R (Function.update S k z') - R S =
              ∫ z, (loss (A (Function.update S k z')) z - loss (A S) z) ∂ρ :=
            (integral_sub hint_a hint_b).symm
          rw [hsub]
          have hnorm := norm_integral_le_of_norm_le_const (μ := ρ) (C := β_W * dist (S k) z')
            (f := fun z => loss (A (Function.update S k z')) z - loss (A S) z)
            (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_sub_comm]
              exact hmstab S k z' z)
          simpa [Real.norm_eq_abs, Measure.real, measure_univ] using hnorm
        let Δ : Fin (m + 1) → (Fin (m + 1) → Z × Z) → ℝ :=
          fun k f => R (hybridDataset f (k.val + 1)) - R (hybridDataset f k.val)
        have hΔ_meas : ∀ k : Fin (m + 1), Measurable (Δ k) := fun k =>
          (hmeas_Rρ.comp (measurable_hybridDataset (k.val + 1))).sub
            (hmeas_Rρ.comp (measurable_hybridDataset k.val))
        have hΔ_bdd : ∀ k f, |Δ k f| ≤ 2 * B := by
          intro k f
          dsimp only [Δ]
          calc
            |R (hybridDataset f (k.val + 1)) - R (hybridDataset f k.val)|
                ≤ |R (hybridDataset f (k.val + 1))| + |R (hybridDataset f k.val)| := abs_sub _ _
            _ ≤ B + B := add_le_add (hR_bdd ρ _) (hR_bdd ρ _)
            _ = 2 * B := by ring
        have hΔ_lip : ∀ k f, |Δ k f| ≤ β_W * dist (f k).1 (f k).2 := by
          intro k f
          dsimp only [Δ]
          rw [hybridDataset_succ_eq_update f k]
          have := hR_mstab (hybridDataset f k.val) k (f k).2
          rwa [hybridDataset_self_eq_fst] at this
        have hΔ_int : ∀ k : Fin (m + 1), Integrable (Δ k) Γ := fun k =>
          Integrable.of_bound (hΔ_meas k).aestronglyMeasurable (2 * B)
            (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact hΔ_bdd k f)
        have hleft : ∫ S', R S' ∂(StatLean.StatisticalLearning.sampleLaw ρ' (m + 1)) =
            ∫ f, R (projDataset₂ f) ∂Γ := by
          rw [← hmp₂.map_eq, integral_map measurable_projDataset₂.aemeasurable hmeas_Rρ.aestronglyMeasurable]
        have hright : ∫ S, R S ∂(StatLean.StatisticalLearning.sampleLaw ρ (m + 1)) =
            ∫ f, R (projDataset₁ f) ∂Γ := by
          rw [← hmp₁.map_eq, integral_map measurable_projDataset₁.aemeasurable hmeas_Rρ.aestronglyMeasurable]
        have hint_R2 : Integrable (fun f => R (projDataset₂ f)) Γ :=
          Integrable.of_bound (hmeas_Rρ.comp measurable_projDataset₂).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact hR_bdd ρ _)
        have hint_R1 : Integrable (fun f => R (projDataset₁ f)) Γ :=
          Integrable.of_bound (hmeas_Rρ.comp measurable_projDataset₁).aestronglyMeasurable B
            (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact hR_bdd ρ _)
        have htelescope : ∀ f : Fin (m + 1) → Z × Z,
            R (projDataset₂ f) - R (projDataset₁ f) = ∑ k : Fin (m + 1), Δ k f := by
          intro f
          have hsum : ∑ k : Fin (m + 1), Δ k f =
              ∑ i ∈ Finset.range (m + 1), (R (hybridDataset f (i + 1)) - R (hybridDataset f i)) := by
            rw [Fin.sum_univ_eq_sum_range (fun i => R (hybridDataset f (i + 1)) - R (hybridDataset f i))]
          rw [hsum, Finset.sum_range_sub (fun i => R (hybridDataset f i)) (m + 1),
            hybridDataset_n, hybridDataset_zero]
        have hstep_enn : ∀ k : Fin (m + 1),
            ENNReal.ofReal |∫ f, Δ k f ∂Γ| ≤ ENNReal.ofReal β_W * ∫⁻ p, edist p.1 p.2 ∂γ := by
          intro k
          have habs : |∫ f, Δ k f ∂Γ| ≤ ∫ f, |Δ k f| ∂Γ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (Δ k)
          calc
            ENNReal.ofReal |∫ f, Δ k f ∂Γ|
                ≤ ENNReal.ofReal (∫ f, |Δ k f| ∂Γ) := ENNReal.ofReal_le_ofReal habs
            _ = ∫⁻ f, ENNReal.ofReal |Δ k f| ∂Γ :=
                  ofReal_integral_eq_lintegral_ofReal (hΔ_int k).abs
                    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            _ ≤ ∫⁻ f, ENNReal.ofReal (β_W * dist (f k).1 (f k).2) ∂Γ :=
                  lintegral_mono fun f => ENNReal.ofReal_le_ofReal (hΔ_lip k f)
            _ = ∫⁻ f, ENNReal.ofReal β_W * edist (f k).1 (f k).2 ∂Γ := by
                  congr 1 with f
                  rw [ENNReal.ofReal_mul hβW, edist_dist]
            _ = ENNReal.ofReal β_W * ∫⁻ f, edist (f k).1 (f k).2 ∂Γ :=
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = ENNReal.ofReal β_W * ∫⁻ p, edist p.1 p.2 ∂γ := by
                  congr 1
                  have hmp_eval : MeasurePreserving (fun f : Fin (m + 1) → Z × Z => f k) Γ γ :=
                    measurePreserving_eval (fun _ : Fin (m + 1) => γ) k
                  rw [← hmp_eval.map_eq, lintegral_map' hmeas_edist.aemeasurable
                    (measurable_pi_apply k).aemeasurable]
        rw [hleft, hright, ← integral_sub hint_R2 hint_R1]
        have hsum_int : ∫ f, (R (projDataset₂ f) - R (projDataset₁ f)) ∂Γ =
            ∑ k : Fin (m + 1), ∫ f, Δ k f ∂Γ := by
          rw [← integral_finsetSum Finset.univ fun k _ => hΔ_int k]
          exact integral_congr_ae (Filter.Eventually.of_forall htelescope)
        rw [hsum_int]
        calc
          ENNReal.ofReal |∑ k : Fin (m + 1), ∫ f, Δ k f ∂Γ|
              ≤ ENNReal.ofReal (∑ k : Fin (m + 1), |∫ f, Δ k f ∂Γ|) :=
                ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
          _ = ∑ k : Fin (m + 1), ENNReal.ofReal |∫ f, Δ k f ∂Γ| :=
                ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _
          _ ≤ ∑ _k : Fin (m + 1), (ENNReal.ofReal β_W * ∫⁻ p, edist p.1 p.2 ∂γ) :=
                Finset.sum_le_sum fun k _ => hstep_enn k
          _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * β_W) * ∫⁻ p, edist p.1 p.2 ∂γ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have htrain_shift :
      |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
        ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
        (n : ℝ) * β_W * (Probability.wasserstein1 ρ ρ').toReal := by
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw_fin) htrain_enn
    rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hβW)] at hreal
  have hdecomp :
      (∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
      (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)) =
      (∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n))) := by
    rw [integral_sub hint1 hint2]
    ring
  rw [hdecomp]
  calc
    |(∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
          StatLean.StatisticalLearning.risk ρ loss (A S'))
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) +
      ((∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
          ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)) -
        (∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
          ∂(StatLean.StatisticalLearning.sampleLaw ρ n)))|
        ≤ |∫ S', (StatLean.StatisticalLearning.risk ρ' loss (A S') -
            StatLean.StatisticalLearning.risk ρ loss (A S'))
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n)| +
          |∫ S', StatLean.StatisticalLearning.risk ρ loss (A S')
            ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
            ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
            ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| := abs_add_le _ _
    _ ≤ (L_z : ℝ) * (Probability.wasserstein1 ρ ρ').toReal +
          (n : ℝ) * β_W * (Probability.wasserstein1 ρ ρ').toReal :=
          add_le_add heval_shift htrain_shift
    _ = ((L_z : ℝ) + (n : ℝ) * β_W) * (Probability.wasserstein1 ρ ρ').toReal := by ring

/-- **Theorem 3J (`n`-Independent Wasserstein-`W₁` Trained-Learner `NearTransfer`):**
When metric-Lipschitz stability decays as `β_W = C / (n * wd)` (`n ≥ 1`), the sample size `n`
cancels completely, yielding `(L_z + C / wd) * (wasserstein1 ρ ρ').toReal`. -/
theorem ridge_trained_learner_wasserstein1_n_independent_transfer
    {n : ℕ} (hn : 1 ≤ n)
    {Z Θ : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (A : (Fin n → Z) → Θ) (loss : Θ → Z → ℝ)
    {B C wd : ℝ} {L_z : ℝ≥0}
    (hC : 0 ≤ C) (hwd : 0 < wd)
    (hmeas : Measurable (fun p : (Fin n → Z) × Z => loss (A p.1) p.2))
    (hmeas_edist : Measurable (fun p : Z × Z => edist p.1 p.2))
    (hbound : ∀ θ z, 0 ≤ loss θ z ∧ loss θ z ≤ B)
    (hlip : ∀ θ, LipschitzWith L_z (loss θ))
    (hmstab : MetricLipschitzStable A loss (C / ((n : ℝ) * wd)))
    (hw_fin : Probability.wasserstein1 ρ ρ' ≠ ⊤) :
    |∫ S', StatLean.StatisticalLearning.risk ρ' loss (A S')
        ∂(StatLean.StatisticalLearning.sampleLaw ρ' n) -
      ∫ S, StatLean.StatisticalLearning.risk ρ loss (A S)
        ∂(StatLean.StatisticalLearning.sampleLaw ρ n)| ≤
      ((L_z : ℝ) + C / wd) * (Probability.wasserstein1 ρ ρ').toReal := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβW : 0 ≤ C / ((n : ℝ) * wd) := div_nonneg hC (mul_nonneg hn_pos.le hwd.le)
  have h := trained_learner_wasserstein1_near_transfer ρ ρ' A loss hmeas hmeas_edist hbound hlip hmstab
    hβW hw_fin
  have hcancel : (n : ℝ) * (C / ((n : ℝ) * wd)) = C / wd := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hwd]
  rwa [hcancel] at h

end GeneralTrainedLearnerTransfer

/-! ## Section 4: Concrete Continuous-Space Non-Vacuous Witnesses on `ℝ` and `Fin d → ℝ` -/

section ContinuousSpaceWitnesses

/-- Continuous uniform probability measure on the interval `[a, a + 1] ⊂ ℝ`. -/
def unifInterval (a : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc a (a + 1))

theorem isProbabilityMeasure_unifInterval (a : ℝ) :
    IsProbabilityMeasure (unifInterval a) := by
  constructor
  unfold unifInterval
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Continuous regularized empirical-mean estimator along feature `φ : Z → ℝ` with weight decay `wd > 0`. -/
def ridgeMeanLearnerOn {Z : Type*} {n : ℕ} (φ : Z → ℝ) (wd : ℝ) (S : Fin n → Z) : ℝ :=
  (∑ i : Fin n, max (0 : ℝ) (min 1 (φ (S i)))) / ((n : ℝ) + wd)

/-- Bounded squared loss `(clamp(θ) - clamp(φ z))² ∈ [0, 1]` on an arbitrary space `Z`. -/
def clampedSqLossOn {Z : Type*} (φ : Z → ℝ) (θ : ℝ) (z : Z) : ℝ :=
  (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ z))) ^ 2

private lemma max_zero_min_one_mem_Icc (x : ℝ) :
    0 ≤ max (0 : ℝ) (min 1 x) ∧ max (0 : ℝ) (min 1 x) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_max_zero_min_one_sub_le (x y : ℝ) :
    |max (0 : ℝ) (min 1 x) - max (0 : ℝ) (min 1 y)| ≤ |x - y| := by
  have h1 : |max (0 : ℝ) (min 1 x) - max (0 : ℝ) (min 1 y)| ≤ |min (1 : ℝ) x - min (1 : ℝ) y| := by
    have := abs_max_sub_max_le_max (0 : ℝ) (min 1 x) (0 : ℝ) (min 1 y)
    simpa [abs_nonneg] using this
  have h2 : |min (1 : ℝ) x - min (1 : ℝ) y| ≤ |x - y| := by
    have := abs_min_sub_min_le_max (1 : ℝ) x (1 : ℝ) y
    simpa [abs_nonneg] using this
  exact h1.trans h2

theorem clampedSqLossOn_bounds {Z : Type*} (φ : Z → ℝ) (θ : ℝ) (z : Z) :
    0 ≤ clampedSqLossOn φ θ z ∧ clampedSqLossOn φ θ z ≤ 1 := by
  unfold clampedSqLossOn
  have hθ := max_zero_min_one_mem_Icc θ
  have hz := max_zero_min_one_mem_Icc (φ z)
  have habs : |max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ z))| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith [sq_abs (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ z)))]

theorem clampedSqLossOn_lipschitz {Z : Type*} [PseudoMetricSpace Z]
    {φ : Z → ℝ} (hφ : LipschitzWith (1 : ℝ≥0) φ) (θ : ℝ) :
    LipschitzWith (2 : ℝ≥0) (clampedSqLossOn φ θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  unfold clampedSqLossOn
  have hθ := max_zero_min_one_mem_Icc θ
  have hx := max_zero_min_one_mem_Icc (φ x)
  have hy := max_zero_min_one_mem_Icc (φ y)
  have hfac :
      (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ x))) ^ 2 -
        (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ y))) ^ 2 =
      (max (0 : ℝ) (min 1 (φ y)) - max (0 : ℝ) (min 1 (φ x))) *
        ((max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ x))) +
          (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ y)))) := by
    ring
  rw [hfac, abs_mul]
  have hsum : |(max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ x))) +
      (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ y)))| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |max (0 : ℝ) (min 1 (φ y)) - max (0 : ℝ) (min 1 (φ x))| ≤ dist x y := by
    rw [abs_sub_comm]
    refine (abs_max_zero_min_one_sub_le (φ x) (φ y)).trans ?_
    simpa [Real.dist_eq] using hφ.dist_le_mul x y
  calc
    |max (0 : ℝ) (min 1 (φ y)) - max (0 : ℝ) (min 1 (φ x))| *
      |(max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ x))) +
        (max (0 : ℝ) (min 1 θ) - max (0 : ℝ) (min 1 (φ y)))|
        ≤ dist x y * 2 := mul_le_mul hdiff hsum (abs_nonneg _) dist_nonneg
    _ = ((2 : ℝ≥0) : ℝ) * dist x y := by norm_num; ring

theorem ridgeMeanLearnerOn_metricLipschitzStable {Z : Type*} [PseudoMetricSpace Z]
    {n : ℕ} (hn : 1 ≤ n) {φ : Z → ℝ} (hφ : LipschitzWith (1 : ℝ≥0) φ) {wd : ℝ} (hwd : 0 < wd) :
    MetricLipschitzStable (ridgeMeanLearnerOn (n := n) φ wd) (clampedSqLossOn φ)
      (2 / ((n : ℝ) + wd)) := by
  intro S i z' z
  have hden_pos : 0 < (n : ℝ) + wd := by positivity
  have hdiff_mean :
      |ridgeMeanLearnerOn φ wd S - ridgeMeanLearnerOn φ wd (Function.update S i z')| ≤
        dist (S i) z' / ((n : ℝ) + wd) := by
    unfold ridgeMeanLearnerOn
    rw [← sub_div, abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsum :
        (∑ j : Fin n, max (0 : ℝ) (min 1 (φ (S j)))) -
          (∑ j : Fin n, max (0 : ℝ) (min 1 (φ (Function.update S i z' j)))) =
        max (0 : ℝ) (min 1 (φ (S i))) - max (0 : ℝ) (min 1 (φ z')) := by
      rw [← Finset.sum_sub_distrib]
      have hsingle := Finset.sum_eq_single (s := Finset.univ) i
        (f := fun j => max (0 : ℝ) (min 1 (φ (S j))) -
          max (0 : ℝ) (min 1 (φ (Function.update S i z' j))))
        (fun j _ hj => by simp [Function.update_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)
      rw [hsingle, Function.update_self]
    rw [hsum]
    refine (abs_max_zero_min_one_sub_le (φ (S i)) (φ z')).trans ?_
    simpa [Real.dist_eq] using hφ.dist_le_mul (S i) z'
  have hθ₁ := max_zero_min_one_mem_Icc (ridgeMeanLearnerOn φ wd S)
  have hθ₂ := max_zero_min_one_mem_Icc (ridgeMeanLearnerOn φ wd (Function.update S i z'))
  have hz := max_zero_min_one_mem_Icc (φ z)
  unfold clampedSqLossOn
  have hfac :
      (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) ^ 2 -
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z))) ^ 2 =
      (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) -
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z')))) *
      ((max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) +
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z)))) := by ring
  rw [hfac, abs_mul]
  have hsum_le :
      |(max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) +
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z)))| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hclamp :
      |max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) -
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z')))| ≤
      dist (S i) z' / ((n : ℝ) + wd) :=
    (abs_max_zero_min_one_sub_le _ _).trans hdiff_mean
  calc
    |max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) -
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z')))| *
      |(max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) +
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z)))|
        ≤ (dist (S i) z' / ((n : ℝ) + wd)) * 2 :=
          mul_le_mul hclamp hsum_le (abs_nonneg _) (div_nonneg dist_nonneg hden_pos.le)
    _ = 2 / ((n : ℝ) + wd) * dist (S i) z' := by ring

theorem ridgeMeanLearnerOn_uniformLossStable {Z : Type*} {n : ℕ} (hn : 1 ≤ n)
    (φ : Z → ℝ) {wd : ℝ} (hwd : 0 < wd) :
    UniformLossStable (ridgeMeanLearnerOn (n := n) φ wd) (clampedSqLossOn φ)
      (2 / ((n : ℝ) + wd)) := by
  intro S i z' z
  have hden_pos : 0 < (n : ℝ) + wd := by positivity
  have hdiff_mean :
      |ridgeMeanLearnerOn φ wd S - ridgeMeanLearnerOn φ wd (Function.update S i z')| ≤
        1 / ((n : ℝ) + wd) := by
    unfold ridgeMeanLearnerOn
    rw [← sub_div, abs_div, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsum :
        (∑ j : Fin n, max (0 : ℝ) (min 1 (φ (S j)))) -
          (∑ j : Fin n, max (0 : ℝ) (min 1 (φ (Function.update S i z' j)))) =
        max (0 : ℝ) (min 1 (φ (S i))) - max (0 : ℝ) (min 1 (φ z')) := by
      rw [← Finset.sum_sub_distrib]
      have hsingle := Finset.sum_eq_single (s := Finset.univ) i
        (f := fun j => max (0 : ℝ) (min 1 (φ (S j))) -
          max (0 : ℝ) (min 1 (φ (Function.update S i z' j))))
        (fun j _ hj => by simp [Function.update_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)
      rw [hsingle, Function.update_self]
    rw [hsum]
    have h1 := max_zero_min_one_mem_Icc (φ (S i))
    have h2 := max_zero_min_one_mem_Icc (φ z')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hθ₁ := max_zero_min_one_mem_Icc (ridgeMeanLearnerOn φ wd S)
  have hθ₂ := max_zero_min_one_mem_Icc (ridgeMeanLearnerOn φ wd (Function.update S i z'))
  have hz := max_zero_min_one_mem_Icc (φ z)
  unfold clampedSqLossOn
  have hfac :
      (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) ^ 2 -
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z))) ^ 2 =
      (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) -
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z')))) *
      ((max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) +
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z)))) := by ring
  rw [hfac, abs_mul]
  have hsum_le :
      |(max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) +
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z)))| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hclamp :
      |max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) -
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z')))| ≤
      1 / ((n : ℝ) + wd) :=
    (abs_max_zero_min_one_sub_le _ _).trans hdiff_mean
  calc
    |max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) -
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z')))| *
      |(max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd S)) - max (0 : ℝ) (min 1 (φ z))) +
        (max (0 : ℝ) (min 1 (ridgeMeanLearnerOn φ wd (Function.update S i z'))) -
          max (0 : ℝ) (min 1 (φ z)))|
        ≤ (1 / ((n : ℝ) + wd)) * 2 :=
          mul_le_mul hclamp hsum_le (abs_nonneg _) (div_nonneg zero_le_one hden_pos.le)
    _ = 2 / ((n : ℝ) + wd) := by ring

/-- Exact translation coupling proving `W₁(unifInterval 0, unifInterval δ) ≤ |δ|` on continuous `ℝ`. -/
theorem wasserstein1_unifInterval_shift_le (δ : ℝ) (hδ : 0 ≤ δ) :
    Probability.wasserstein1 (unifInterval 0) (unifInterval δ) ≤ ENNReal.ofReal δ := by
  have : IsProbabilityMeasure (unifInterval 0) := isProbabilityMeasure_unifInterval 0
  have : IsProbabilityMeasure (unifInterval δ) := isProbabilityMeasure_unifInterval δ
  let f : ℝ → ℝ × ℝ := fun x => (x, x + δ)
  have hf : Measurable f := measurable_id.prodMk (measurable_add_const δ)
  let γ : Measure (ℝ × ℝ) := (unifInterval 0).map f
  have hshift : (unifInterval 0).map (fun x : ℝ => x + δ) = unifInterval δ := by
    ext E hE
    unfold unifInterval
    rw [Measure.map_apply (measurable_add_const δ) hE,
      Measure.restrict_apply ((measurable_add_const δ) hE),
      Measure.restrict_apply hE]
    have hpre : (fun x : ℝ => x + δ) ⁻¹' E ∩ Set.Icc 0 (0 + 1) =
        (fun x : ℝ => x + δ) ⁻¹' (E ∩ Set.Icc δ (δ + 1)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    have hmp : MeasurePreserving (fun x : ℝ => x + δ) volume volume :=
      measurePreserving_add_right volume δ
    exact hmp.measure_preimage (hE.inter measurableSet_Icc).nullMeasurableSet
  have hγ : Probability.IsCoupling (unifInterval 0) (unifInterval δ) γ := by
    constructor
    · unfold γ
      rw [Measure.map_map measurable_fst hf]
      exact Measure.map_id
    · unfold γ
      rw [Measure.map_map measurable_snd hf]
      exact hshift
  calc
    Probability.wasserstein1 (unifInterval 0) (unifInterval δ)
        ≤ ∫⁻ p, edist p.1 p.2 ∂γ := Probability.wasserstein1_le_of_coupling hγ
    _ = ∫⁻ x, edist x (x + δ) ∂(unifInterval 0) := by
          unfold γ
          rw [lintegral_map continuous_edist.measurable hf]
    _ = ∫⁻ _x, ENNReal.ofReal δ ∂(unifInterval 0) := by
          congr 1 with x
          rw [edist_dist, Real.dist_eq]
          simp [abs_of_nonneg hδ]
    _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]

/-- Exact TV upper bound `tvDist (unifInterval 0) (unifInterval δ) ≤ ENNReal.ofReal δ` for
`0 ≤ δ ≤ 1` on continuous `ℝ`. -/
theorem tvDist_unifInterval_shift_le {δ : ℝ} (hδ0 : 0 ≤ δ) :
    Probability.tvDist (unifInterval 0) (unifInterval δ) ≤ ENNReal.ofReal δ := by
  refine iSup₂_le fun E hE => ENNReal.ofReal_le_ofReal ?_
  unfold unifInterval
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
  have hvol0_ne : volume (E ∩ Set.Icc (0 : ℝ) (0 + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hvolδ_ne : volume (E ∩ Set.Icc δ (δ + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hsub1 : (E ∩ Set.Icc (0 : ℝ) (0 + 1)) \ (E ∩ Set.Icc δ (δ + 1)) ⊆ Set.Icc 0 δ := by
    intro x hx
    rcases hx with ⟨⟨hxE, hx0, hx1⟩, hnot⟩
    refine ⟨hx0, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hxE, hgt.le, by linarith⟩
  have hsub2 : (E ∩ Set.Icc δ (δ + 1)) \ (E ∩ Set.Icc (0 : ℝ) (0 + 1)) ⊆ Set.Icc 1 (δ + 1) := by
    intro x hx
    rcases hx with ⟨⟨hxE, hx0, hx1⟩, hnot⟩
    refine ⟨?_, hx1⟩
    by_contra hlt
    push Not at hlt
    exact hnot ⟨hxE, by linarith, by linarith⟩
  have hdiff1 :
      (volume (E ∩ Set.Icc (0 : ℝ) (0 + 1))).toReal -
        (volume (E ∩ Set.Icc δ (δ + 1))).toReal ≤ δ := by
    set A := E ∩ Set.Icc (0 : ℝ) (0 + 1)
    set B := E ∩ Set.Icc δ (δ + 1)
    have hA : MeasurableSet A := hE.inter measurableSet_Icc
    have hB : MeasurableSet B := hE.inter measurableSet_Icc
    have hsplit : volume A = volume (A ∩ B) + volume (A \ B) := by
      have hdisj : Disjoint (A ∩ B) (A \ B) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      rw [← measure_union hdisj (hA.diff hB), Set.inter_union_sdiff]
    have hle1 : volume (A ∩ B) ≤ volume B := measure_mono Set.inter_subset_right
    have hle2 : volume (A \ B) ≤ ENNReal.ofReal δ := by
      calc volume (A \ B) ≤ volume (Set.Icc (0 : ℝ) δ) := measure_mono hsub1
        _ = ENNReal.ofReal (δ - 0) := Real.volume_Icc
        _ = ENNReal.ofReal δ := by ring_nf
    have hAB_ne : volume (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hvol0_ne (measure_mono Set.inter_subset_left)
    have hdiff_ne : volume (A \ B) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle2
    have hr := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hAB_ne hdiff_ne] at hr
    have hr1 := ENNReal.toReal_mono hvolδ_ne hle1
    have hr2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
    rw [ENNReal.toReal_ofReal hδ0] at hr2
    linarith
  have hdiff2 :
      (volume (E ∩ Set.Icc δ (δ + 1))).toReal -
        (volume (E ∩ Set.Icc (0 : ℝ) (0 + 1))).toReal ≤ δ := by
    set A := E ∩ Set.Icc (0 : ℝ) (0 + 1)
    set B := E ∩ Set.Icc δ (δ + 1)
    have hA : MeasurableSet A := hE.inter measurableSet_Icc
    have hB : MeasurableSet B := hE.inter measurableSet_Icc
    have hsplit : volume B = volume (B ∩ A) + volume (B \ A) := by
      have hdisj : Disjoint (B ∩ A) (B \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      rw [← measure_union hdisj (hB.diff hA), Set.inter_union_sdiff]
    have hle1 : volume (B ∩ A) ≤ volume A := measure_mono Set.inter_subset_right
    have hle2 : volume (B \ A) ≤ ENNReal.ofReal δ := by
      calc volume (B \ A) ≤ volume (Set.Icc (1 : ℝ) (δ + 1)) := measure_mono hsub2
        _ = ENNReal.ofReal ((δ + 1) - 1) := Real.volume_Icc
        _ = ENNReal.ofReal δ := by ring_nf
    have hBA_ne : volume (B ∩ A) ≠ ⊤ := ne_top_of_le_ne_top hvolδ_ne (measure_mono Set.inter_subset_left)
    have hdiff_ne : volume (B \ A) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle2
    have hr := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hBA_ne hdiff_ne] at hr
    have hr1 := ENNReal.toReal_mono hvol0_ne hle1
    have hr2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
    rw [ENNReal.toReal_ofReal hδ0] at hr2
    linarith
  exact abs_le.mpr ⟨by linarith, hdiff1⟩

/-- **Concrete Continuous-Space Witness on `ℝ` (`Unif[0, 1]` → `Unif[1/10, 11/10]`, `n = 20`, `wd = 2`):**
Simultaneously instantiates:
1. Continuous Bousquet–Elisseeff expected generalization gap `≤ 1 / 11`,
2. Continuous TV trained-learner `NearTransfer` `≤ 31 / 110 < 3 / 10`, and
3. Continuous Wasserstein `W₁` trained-learner `NearTransfer` `≤ 42 / 110 < 2 / 5`
with ZERO `[Fintype]`! -/
theorem continuous_real_stability_and_transfer_witness :
    (|∫ S, (StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S) -
        StatLean.StatisticalLearning.empRisk (clampedSqLossOn (id : ℝ → ℝ)) S
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S))
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 20)| ≤ (1 / 11 : ℝ)) ∧
    (|∫ S', StatLean.StatisticalLearning.risk (unifInterval (1 / 10)) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S')
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval (1 / 10)) 20) -
      ∫ S, StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S)
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 20)| ≤ (31 / 110 : ℝ)) ∧
    (|∫ S', StatLean.StatisticalLearning.risk (unifInterval (1 / 10)) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S')
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval (1 / 10)) 20) -
      ∫ S, StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ))
          (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S)
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 20)| ≤ (42 / 110 : ℝ)) := by
  have : IsProbabilityMeasure (unifInterval 0) := isProbabilityMeasure_unifInterval 0
  have : IsProbabilityMeasure (unifInterval (1 / 10)) := isProbabilityMeasure_unifInterval (1 / 10)
  have hclamp_cont : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hA_cont : Continuous (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2) := by
    unfold ridgeMeanLearnerOn
    exact (continuous_finsetSum Finset.univ fun i _ => hclamp_cont.comp (continuous_apply i)).div_const _
  have hmeas_loss : Measurable (fun p : (Fin 20 → ℝ) × ℝ =>
      clampedSqLossOn (id : ℝ → ℝ) (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 p.1) p.2) := by
    unfold clampedSqLossOn
    exact (((hclamp_cont.comp (hA_cont.comp continuous_fst)).sub
      (hclamp_cont.comp continuous_snd)).pow 2).measurable
  have hstab := ridgeMeanLearnerOn_uniformLossStable (Z := ℝ) (n := 20) (by omega)
    (id : ℝ → ℝ) (wd := 2) (by norm_num)
  have hmstab := ridgeMeanLearnerOn_metricLipschitzStable (Z := ℝ) (n := 20) (by omega)
    (LipschitzWith.id : LipschitzWith (1 : ℝ≥0) (id : ℝ → ℝ)) (wd := 2) (by norm_num)
  have hβ_eq : (2 : ℝ) / ((20 : ℕ) + (2 : ℝ)) = 1 / 11 := by norm_num
  rw [hβ_eq] at hstab hmstab
  have hbe : |∫ S, (StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ))
        (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S) -
      StatLean.StatisticalLearning.empRisk (clampedSqLossOn (id : ℝ → ℝ)) S
        (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2 S))
      ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 20)| ≤ 1 / 11 :=
    uniformStability_expected_genGap_le_bounded (by omega) (unifInterval 0)
      (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2) (clampedSqLossOn (id : ℝ → ℝ)) hmeas_loss
      (fun θ z => by
        rw [abs_of_nonneg (clampedSqLossOn_bounds (id : ℝ → ℝ) θ z).1]
        exact (clampedSqLossOn_bounds (id : ℝ → ℝ) θ z).2)
      hstab
  have htv_toReal : (Probability.tvDist (unifInterval 0) (unifInterval (1 / 10))).toReal ≤ 1 / 10 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (tvDist_unifInterval_shift_le (δ := 1 / 10) (by norm_num))
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have htv_tr := trained_learner_stability_tv_near_transfer_general
    (unifInterval 0) (unifInterval (1 / 10)) (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2)
    (clampedSqLossOn (id : ℝ → ℝ)) hmeas_loss (clampedSqLossOn_bounds (id : ℝ → ℝ)) hstab
    (by norm_num) htv_toReal
  have hw_le := wasserstein1_unifInterval_shift_le (1 / 10) (by norm_num)
  have hw_ne : Probability.wasserstein1 (unifInterval 0) (unifInterval (1 / 10)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw_le
  have hw_toReal : (Probability.wasserstein1 (unifInterval 0) (unifInterval (1 / 10))).toReal ≤ 1 / 10 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hw_tr := trained_learner_wasserstein1_near_transfer
    (unifInterval 0) (unifInterval (1 / 10)) (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := 20) 2)
    (clampedSqLossOn (id : ℝ → ℝ)) hmeas_loss continuous_edist.measurable
    (clampedSqLossOn_bounds (id : ℝ → ℝ))
    (clampedSqLossOn_lipschitz (LipschitzWith.id : LipschitzWith (1 : ℝ≥0) (id : ℝ → ℝ)))
    hmstab (by norm_num) hw_ne
  refine ⟨hbe, ?_, ?_⟩
  · refine htv_tr.trans (le_of_eq ?_)
    norm_num
  · refine hw_tr.trans ?_
    calc
      (((2 : ℝ≥0) : ℝ) + ((20 : ℕ) : ℝ) * (1 / 11 : ℝ)) *
          (Probability.wasserstein1 (unifInterval 0) (unifInterval (1 / 10))).toReal
          ≤ (((2 : ℝ≥0) : ℝ) + ((20 : ℕ) : ℝ) * (1 / 11 : ℝ)) * (1 / 10) :=
            mul_le_mul_of_nonneg_left hw_toReal (by norm_num)
      _ = 42 / 110 := by norm_num

/-- **Concrete Continuous-Space Pure-DP Markov Kernel on `ℝ`:**
A data-dependent two-component continuous mixture kernel on `ℝ` whose mixture weight tracks
`max 0 (min 1 (ridgeMeanLearnerOn id 1 S))` within `[2/5, 3/5]`, ensuring `(1/2)`-pure differential
privacy on continuous `ℝ` (zero `[Fintype]`). -/
def continuousMixtureDPKernel (n : ℕ) : Kernel (Fin n → ℝ) ℝ where
  toFun S :=
    ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) •
      unifInterval 0 +
    ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) •
      unifInterval 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E _ => ?_
    have hclamp_cont : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hA_cont : Continuous (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := n) 1) := by
      unfold ridgeMeanLearnerOn
      exact (continuous_finsetSum Finset.univ fun i _ =>
        hclamp_cont.comp (continuous_apply i)).div_const _
    have hm1 : Measurable (fun S : Fin n → ℝ =>
        ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
          max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S)))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.add (measurable_const.mul (hclamp_cont.comp hA_cont).measurable))
    have hm2 : Measurable (fun S : Fin n → ℝ =>
        ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
          max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S)))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.sub (measurable_const.mul (hclamp_cont.comp hA_cont).measurable))
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (hm1.mul_const _).add (hm2.mul_const _)

theorem isMarkovKernel_continuousMixtureDPKernel (n : ℕ) :
    IsMarkovKernel (continuousMixtureDPKernel n) := by
  have : IsProbabilityMeasure (unifInterval 0) := isProbabilityMeasure_unifInterval 0
  have : IsProbabilityMeasure (unifInterval 1) := isProbabilityMeasure_unifInterval 1
  refine ⟨fun S => ⟨?_⟩⟩
  change (ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) •
      unifInterval 0 +
    ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) •
      unifInterval 1) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hc := max_zero_min_one_mem_Icc (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := n) 1 S)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num

theorem continuousMixtureDPKernel_pureDP (n : ℕ) :
    PureDPKernel (continuousMixtureDPKernel n) (1 / 2) := by
  intro S i z' E _
  change (ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) •
      unifInterval 0 +
    ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) •
      unifInterval 1) E ≤
    ENNReal.ofReal (Real.exp (1 / 2)) *
      (ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
          max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 (Function.update S i z')))) •
        unifInterval 0 +
      ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
          max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 (Function.update S i z')))) •
        unifInterval 1) E
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hc1 := max_zero_min_one_mem_Icc (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := n) 1 S)
  have hc2 := max_zero_min_one_mem_Icc
    (ridgeMeanLearnerOn (id : ℝ → ℝ) (n := n) 1 (Function.update S i z'))
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have h1 : ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) ≤
      ENNReal.ofReal (Real.exp (1 / 2)) *
        ENNReal.ofReal ((1 / 2 : ℝ) + (1 / 10 : ℝ) *
          max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 (Function.update S i z')))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h2 : ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
        max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 S))) ≤
      ENNReal.ofReal (Real.exp (1 / 2)) *
        ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 10 : ℝ) *
          max (0 : ℝ) (min 1 (ridgeMeanLearnerOn (id : ℝ → ℝ) 1 (Function.update S i z')))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 zero_le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 zero_le

/-- **Concrete Continuous-Space Pure-DP Generalization Witness on `ℝ` (`n = 10`, `ε_dp = 1/2`):**
Certifies non-vacuously that `continuousMixtureDPKernel 10` on `Unif[0, 1]` satisfies the exact
general-space Pure-DP expected generalization gap `≤ Real.exp (1 / 2) - 1 < 1`. -/
theorem continuous_real_pureDP_witness :
    |∫ S, (∫ θ, (StatLean.StatisticalLearning.risk (unifInterval 0) (clampedSqLossOn (id : ℝ → ℝ)) θ -
          StatLean.StatisticalLearning.empRisk (clampedSqLossOn (id : ℝ → ℝ)) S θ)
          ∂(continuousMixtureDPKernel 10 S))
        ∂(StatLean.StatisticalLearning.sampleLaw (unifInterval 0) 10)| ≤
      Real.exp (1 / 2) - 1 := by
  have : IsProbabilityMeasure (unifInterval 0) := isProbabilityMeasure_unifInterval 0
  have : IsMarkovKernel (continuousMixtureDPKernel 10) := isMarkovKernel_continuousMixtureDPKernel 10
  have hclamp_cont : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmeas : Measurable (Function.uncurry (clampedSqLossOn (id : ℝ → ℝ))) := by
    have hcont : Continuous (Function.uncurry (clampedSqLossOn (id : ℝ → ℝ))) :=
      (((hclamp_cont.comp continuous_fst).sub (hclamp_cont.comp continuous_snd)).pow 2)
    exact hcont.measurable
  have h := pureDPKernel_expected_genGap_le_general (by omega) (unifInterval 0)
    (continuousMixtureDPKernel 10) (clampedSqLossOn (id : ℝ → ℝ)) (by norm_num) hmeas
    (clampedSqLossOn_bounds (id : ℝ → ℝ)) (continuousMixtureDPKernel_pureDP 10)
  simpa [one_mul] using h

/-- Continuous uniform product probability measure on `[0, 1]^d ⊂ ℝ^d`. -/
def unifCube (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => unifInterval 0)

/-- **Concrete High-Dimensional Continuous Witness on `ℝ^8` (`Fin 8 → ℝ`):**
Instantiates general-space Bousquet–Elisseeff stability on the continuous 8-dimensional product
measure `unifCube 8` (ZERO `[Fintype]`). -/
theorem continuous_r8_stability_witness :
    |∫ S, (StatLean.StatisticalLearning.risk (unifCube 8)
            (clampedSqLossOn (fun x : Fin 8 → ℝ => x 0))
            (ridgeMeanLearnerOn (fun x : Fin 8 → ℝ => x 0) (n := 20) 2 S) -
          StatLean.StatisticalLearning.empRisk (clampedSqLossOn (fun x : Fin 8 → ℝ => x 0)) S
            (ridgeMeanLearnerOn (fun x : Fin 8 → ℝ => x 0) (n := 20) 2 S))
        ∂(StatLean.StatisticalLearning.sampleLaw (unifCube 8) 20)| ≤ (1 / 11 : ℝ) := by
  have : IsProbabilityMeasure (unifInterval 0) := isProbabilityMeasure_unifInterval 0
  have : IsProbabilityMeasure (unifCube 8) := by unfold unifCube; infer_instance
  let coord0 : (Fin 8 → ℝ) → ℝ := fun x => x 0
  have hclamp_cont : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hA_cont : Continuous (ridgeMeanLearnerOn coord0 (n := 20) 2) := by
    unfold ridgeMeanLearnerOn
    exact (continuous_finsetSum Finset.univ fun i _ =>
      hclamp_cont.comp ((continuous_apply 0).comp (continuous_apply i))).div_const _
  have hmeas : Measurable (fun p : (Fin 20 → (Fin 8 → ℝ)) × (Fin 8 → ℝ) =>
      clampedSqLossOn coord0 (ridgeMeanLearnerOn coord0 (n := 20) 2 p.1) p.2) := by
    have h1 : Continuous (fun p : (Fin 20 → (Fin 8 → ℝ)) × (Fin 8 → ℝ) =>
        ridgeMeanLearnerOn coord0 (n := 20) 2 p.1) := hA_cont.comp continuous_fst
    have h2 : Continuous (fun p : (Fin 20 → (Fin 8 → ℝ)) × (Fin 8 → ℝ) => coord0 p.2) :=
      (continuous_apply 0).comp continuous_snd
    exact (((hclamp_cont.comp h1).sub (hclamp_cont.comp h2)).pow 2).measurable
  have hstab := ridgeMeanLearnerOn_uniformLossStable (Z := Fin 8 → ℝ) (n := 20) (by omega)
    coord0 (wd := 2) (by norm_num)
  have hβ : (2 : ℝ) / ((20 : ℕ) + (2 : ℝ)) = 1 / 11 := by norm_num
  rw [hβ] at hstab
  exact uniformStability_expected_genGap_le_bounded (by omega) (unifCube 8)
    (ridgeMeanLearnerOn coord0 (n := 20) 2) (clampedSqLossOn coord0) hmeas
    (fun θ x => by
      rw [abs_of_nonneg (clampedSqLossOn_bounds coord0 θ x).1]
      exact (clampedSqLossOn_bounds coord0 θ x).2)
    hstab

end ContinuousSpaceWitnesses

end OpenTheory.Generative.MeasureStabilityTransfer
