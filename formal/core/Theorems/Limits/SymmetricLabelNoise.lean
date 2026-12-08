import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Foundations.Probability.TotalVariation
import Foundations.Probability.Pinsker
import Foundations.Probability.BinomialTail
import Problems.Guarantees
import Problems.Dominance
import StatLean.StatisticalLearning.Core.SampleLaw
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Information-Theoretic Limits Under Guarded Symmetric Label Noise

Layer 5 (`Theorems.Limits.SymmetricLabelNoise`) upward lift of the task-agnostic symmetric
label-noise theory onto arbitrary finite nonempty input and label spaces `[Fintype X] [Nonempty X]`
and `[Fintype Y] [Nonempty Y]`, grounded on `Assumptions.World.Task.GuardedSymmetricLabelNoise`,
`Foundations.Probability.{TotalVariation,Pinsker}`, `Objects.Setup`, and `Problems.{Guarantees,Dominance}`:

* **Canonical kernel & exact risk decomposition:**
  - `symLabelNoiseKernel` and `symLabelNoiseKernel_guarded`;
  - `symLabelNoise_zeroOne_risk_eq`: `risk(h) = η * (|Y| - 1) / |Y| + (1 - η) * disagreeFrac h f*`;
  - `symLabelNoise_zeroOne_risk_target` and `symLabelNoise_bayesRisk_eq`: `f*` is Bayes-optimal
    for every `η ≤ 1`, with excess `0-1` risk exactly `(1 - η) * disagreeFrac h f*`;
* **Exact 1-sample TV & KL divergences and `n`-sample tensorization:**
  - `symLabelNoise_tvDist_eq`: `tvDist ρ₁ ρ₂ = (1 - η) * disagreeFrac f₁ f₂`;
  - `symLabelNoise_tvDist_le`: `tvDist (sampleLaw ρ₁ n) (sampleLaw ρ₂ n) ≤ n * (1 - η) * disagreeFrac f₁ f₂`;
  - `klDiv_prod_le` and `klDiv_sampleLaw_le`: general product & IID KL tensorization;
  - `symLabelNoise_klDiv_eq`: exact 1-sample KL `disagreeFrac f₁ f₂ * (1 - η) * log (1 + |Y| (1 - η) / η)`;
  - `symLabelNoise_klDiv_le` and `symLabelNoise_sampleLaw_klDiv_le`: chi-squared `n`-sample KL
    upper bound `n * (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂`;
* **Two-point Le Cam minimax lower bounds:**
  - `symLabelNoise_leCam_kl_lower_bound`: sharp `Ω(η / (|Y| * (1 - η)² * disagreeFrac f₁ f₂))`
    sample-complexity barrier for exact recovery, disagreement, and excess `0-1` risk;
  - `symLabelNoise_leCam_tv_lower_bound`: TV Le Cam lower bound working across all `η ≤ 1`
    including the noiseless boundary `η = 0`;
  - `TheoremFamily` export `symLabelNoise_leCam_kl_family`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World
open OpenTheory.Assumptions.World.Task
open OpenTheory.Problems
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Limits.SymmetricLabelNoise

/-! ## Finite Disagreement Geometry & Zero-One Pointwise Loss -/

section Disagreement

variable {X Y : Type*} [Fintype X]

/-- Pointwise `0-1` loss for any predictor `h : X → Y` on labelled example `z : X × Y`. -/
def zeroOnePointLoss (h : X → Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 then 0 else 1

/-- Finite set of inputs on which `h` and `f` disagree. -/
def disagreeSet (h f : X → Y) : Finset X :=
  Finset.univ.filter (fun x => h x ≠ f x)

/-- Number of inputs on which `h` and `f` disagree. -/
def disagreeCount (h f : X → Y) : ℕ :=
  (disagreeSet h f).card

/-- Fraction of inputs on which `h` and `f` disagree (uniform population `0-1` disagreement). -/
def disagreeFrac (h f : X → Y) : ℝ :=
  (disagreeCount h f : ℝ) / (Fintype.card X : ℝ)

theorem disagreeFrac_nonneg (h f : X → Y) : 0 ≤ disagreeFrac h f := by
  unfold disagreeFrac; positivity

theorem disagreeFrac_self (f : X → Y) : disagreeFrac f f = 0 := by
  simp [disagreeFrac, disagreeCount, disagreeSet]

theorem disagreeFrac_comm (h f : X → Y) : disagreeFrac h f = disagreeFrac f h := by
  have hset : disagreeSet h f = disagreeSet f h := by
    ext x; simp [disagreeSet, ne_comm]
  simp [disagreeFrac, disagreeCount, hset]

theorem disagreeFrac_triangle (f₁ f₂ g : X → Y) :
    disagreeFrac f₁ f₂ ≤ disagreeFrac g f₁ + disagreeFrac g f₂ := by
  have hsub : disagreeSet f₁ f₂ ⊆ disagreeSet g f₁ ∪ disagreeSet g f₂ := by
    intro x hx
    simp only [disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_cases h1 : g x = f₁ x
    · right; intro h2; exact hx (h1.symm.trans h2)
    · left; exact h1
  have hcard : disagreeCount f₁ f₂ ≤ disagreeCount g f₁ + disagreeCount g f₂ :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (disagreeCount f₁ f₂ : ℝ) ≤ (disagreeCount g f₁ : ℝ) + (disagreeCount g f₂ : ℝ) := by
    exact_mod_cast hcard
  unfold disagreeFrac
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)

theorem taskDist_uniformOn_eq_disagreeFrac [MeasurableSpace X] [MeasurableSingletonClass X]
    (h f : X → Y) :
    taskDist (uniformOn (Set.univ : Set X)) h f = ENNReal.ofReal (disagreeFrac h f) := by
  have hset : {x : X | h x ≠ f x} = (disagreeSet h f : Set X) := by
    ext x; simp [disagreeSet]
  rw [taskDist, uniformOn_univ, hset, Measure.count_apply_finset]
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · have hzero : (disagreeSet h f).card = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_univ _)
    simp [disagreeFrac, disagreeCount, hzero, h0]
  · rw [disagreeFrac, disagreeCount, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hpos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end Disagreement

/-! ## Canonical Symmetric Label-Noise Kernel & Exact Risk Decomposition -/

section KernelAndRisk

/-- Canonical symmetric label-noise kernel on finite spaces: emits `f x` with probability `1 - η`
and a uniform label in `Y` with probability `η`. -/
def symLabelNoiseKernel {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : X → Y) (η : ℝ≥0∞) : Kernel X Y where
  toFun x := (1 - η) • Measure.dirac (f x) + η • uniformOn (Set.univ : Set Y)
  measurable' := measurable_of_countable _

theorem symLabelNoiseKernel_guarded {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : X → Y) {η : ℝ≥0∞} (hη : η ≤ 1) :
    GuardedSymmetricLabelNoise (symLabelNoiseKernel f η) f η where
  symmetricLabelNoise := fun _ => rfl
  eta_le_one := hη

theorem symLabelNoise_apply_singleton {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ f η) (x : X) (y : Y) :
    κ x {y} = (1 - η) * (if y = f x then 1 else 0) + η * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [hG.symmetricLabelNoise x, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
    uniformOn_univ, Measure.count_singleton' (measurableSet_singleton y), one_div]
  congr 1
  by_cases hy : y = f x <;> simp [hy, eq_comm]

theorem dataLaw_symLabelNoise_singleton {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ f η) (x : X) (y : Y) :
    ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) {(x, y)} =
      (Fintype.card X : ℝ≥0∞)⁻¹ * κ x {y} := by
  have : IsMarkovKernel κ := hG.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  rw [Measure.compProd_apply (measurableSet_singleton (x, y)), lintegral_fintype]
  have hterm : ∀ a : X,
      κ a (Prod.mk a ⁻¹' {(x, y)}) * uniformOn (Set.univ : Set X) {a} =
        if a = x then (Fintype.card X : ℝ≥0∞)⁻¹ * κ x {y} else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax
      have hpre : Prod.mk a ⁻¹' ({(a, y)} : Set (X × Y)) = {y} := by ext b; simp
      simp only [↓reduceIte, hpre, uniformOn_univ,
        Measure.count_singleton' (measurableSet_singleton a), one_div, mul_comm]
    · have hpre : Prod.mk a ⁻¹' ({(x, y)} : Set (X × Y)) = ∅ := by ext b; simp [hax]
      simp only [hax, ↓reduceIte, hpre, measure_empty, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Exact `0-1` risk decomposition under `GuardedSymmetricLabelNoise`:**
for any finite nonempty input space `X`, finite nonempty label space `Y`, guarded symmetric
label-noise kernel `κ` with target `fstar` and rate `η ≤ 1`, and any predictor `h : X → Y`:
`risk(h) = η * (|Y| - 1) / |Y| + (1 - η) * disagreeFrac h fstar`. -/
theorem symLabelNoise_zeroOne_risk_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) (h : X → Y) :
    StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) zeroOnePointLoss h =
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) +
        (1 - η.toReal) * disagreeFrac h fstar := by
  have : IsMarkovKernel κ := hG.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ
  have : IsProbabilityMeasure ρ := by dsimp only [ρ]; infer_instance
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG.eta_le_one
  have h1η_top : 1 - η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have h01 : ∀ z : X × Y, zeroOnePointLoss h z = 0 ∨ zeroOnePointLoss h z = 1 := fun z => by
    unfold zeroOnePointLoss; split_ifs <;> simp
  have hrisk_eq : StatLean.StatisticalLearning.risk ρ zeroOnePointLoss h =
      ρ.real {z : X × Y | h z.1 ≠ z.2} := by
    rw [OpenTheory.BinomialTail.risk_eq_measureReal h01 (measurable_of_countable _)]
    congr 1; ext z; unfold zeroOnePointLoss; by_cases hz : h z.1 = z.2 <;> simp [hz]
  rw [hrisk_eq]
  have hmeas_err : ρ {z : X × Y | h z.1 ≠ z.2} =
      (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x : X, κ x ({h x}ᶜ) := by
    dsimp only [ρ]
    rw [Measure.compProd_apply (Set.toFinite _).measurableSet, lintegral_fintype]
    have hterm : ∀ x : X,
        κ x (Prod.mk x ⁻¹' {z : X × Y | h z.1 ≠ z.2}) * uniformOn (Set.univ : Set X) {x} =
          (Fintype.card X : ℝ≥0∞)⁻¹ * κ x ({h x}ᶜ) := by
      intro x
      have hpre : Prod.mk x ⁻¹' {z : X × Y | h z.1 ≠ z.2} = ({h x} : Set Y)ᶜ := by
        ext y; simp [ne_comm]
      rw [hpre, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton x),
        one_div, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
  have hslice : ∀ x : X,
      (κ x ({h x}ᶜ)).toReal =
        η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) +
          if h x ≠ fstar x then (1 - η.toReal) else 0 := by
    intro x
    have : IsProbabilityMeasure (κ x) := hG.isProbabilityMeasure_apply x
    rw [measure_compl (measurableSet_singleton (h x)) (measure_ne_top (κ x) _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      symLabelNoise_apply_singleton hG x (h x)]
    have hY_ne0 : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hY_ne0),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hG.eta_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hxf : h x = fstar x
    · simp only [hxf, ↓reduceIte, ENNReal.toReal_one, mul_one, ne_eq, not_true_eq_false, add_zero]
      field_simp [hYpos.ne']; ring
    · simp only [hxf, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add, ne_eq, not_false_eq_true]
      field_simp [hYpos.ne']; ring
  rw [Measure.real, hmeas_err, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => measure_ne_top (κ x) _)]
  simp_rw [hslice, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter (fun x : X => h x ≠ fstar x)).card = disagreeCount h fstar := rfl
  rw [hcnt, mul_add]
  unfold disagreeFrac
  field_simp [hXpos.ne', hYpos.ne']

/-- Exact `0-1` risk of the true target `fstar` under `GuardedSymmetricLabelNoise`. -/
theorem symLabelNoise_zeroOne_risk_target {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) :
    StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) zeroOnePointLoss fstar =
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) := by
  rw [symLabelNoise_zeroOne_risk_eq hG fstar, disagreeFrac_self, mul_zero, add_zero]

/-- **Exact Bayes risk under `GuardedSymmetricLabelNoise`:** `fstar` is Bayes-optimal for all
`η ≤ 1`, with `bayesRisk = risk(fstar) = η * (|Y| - 1) / |Y|` and exact excess risk
`risk(h) - bayesRisk = (1 - η) * disagreeFrac h fstar`. -/
theorem symLabelNoise_bayesRisk_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) :
    StatLean.StatisticalLearning.bestRisk
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) {g : X → Y | Measurable g} zeroOnePointLoss =
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) := by
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have hge : ∀ g : X → Y,
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) ≤
        StatLean.StatisticalLearning.risk
          ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) zeroOnePointLoss g := by
    intro g
    rw [symLabelNoise_zeroOne_risk_eq hG g]
    have hnn : 0 ≤ (1 - η.toReal) * disagreeFrac g fstar :=
      mul_nonneg (by linarith) (disagreeFrac_nonneg g fstar)
    linarith
  unfold StatLean.StatisticalLearning.bestRisk
  apply le_antisymm
  · refine csInf_le ⟨η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ), ?_⟩ ?_
    · rintro _ ⟨g, -, rfl⟩; exact hge g
    · exact ⟨fstar, measurable_of_countable _, symLabelNoise_zeroOne_risk_target hG⟩
  · refine le_csInf ⟨_, ⟨fstar, measurable_of_countable _, rfl⟩⟩ ?_
    rintro _ ⟨g, -, rfl⟩; exact hge g

end KernelAndRisk

/-! ## Exact TV, KL Tensorization, and Two-Point Minimax Lower Bounds -/

section TVAndKL

/-- **Exact 1-sample TV distance under `GuardedSymmetricLabelNoise`:**
`tvDist ρ₁ ρ₂ = (1 - η) * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_tvDist_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η) :
    OpenTheory.Probability.tvDist
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁)
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) =
      ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₁
  let ρ₂ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂]; infer_instance
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have h1η_top : 1 - η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  have hY_ne0 : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hpt_diff : ∀ x : X, ∀ y : Y,
      (ρ₁ {(x, y)}).toReal - (ρ₂ {(x, y)}).toReal =
        (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
          ((if y = f₁ x then (1 : ℝ) else 0) - (if y = f₂ x then 1 else 0)) := by
    intro x y
    dsimp only [ρ₁, ρ₂]
    rw [dataLaw_symLabelNoise_singleton hG₁ x y, dataLaw_symLabelNoise_singleton hG₂ x y,
      symLabelNoise_apply_singleton hG₁ x y, symLabelNoise_apply_singleton hG₂ x y,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hY_ne0),
      ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hY_ne0)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hG₁.eta_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
    have hif : ∀ (b : Prop) [Decidable b], ((if b then (1 : ℝ≥0∞) else 0)).toReal =
        if b then (1 : ℝ) else 0 := fun b _ => by split_ifs <;> simp
    rw [hif, hif]
    ring
  have hmeas_sum : ∀ (P : Measure (X × Y)) [IsFiniteMeasure P] (A : Set (X × Y)),
      (P A).toReal = ∑ x : X, ∑ y : Y, if (x, y) ∈ A then (P {(x, y)}).toReal else 0 := by
    intro P _ A
    have hA : A = ⋃ z ∈ Finset.univ.filter (fun z : X × Y => z ∈ A), ({z} : Set (X × Y)) := by
      ext z; simp
    have hsum : P A = ∑ z ∈ Finset.univ.filter (fun z : X × Y => z ∈ A), P {z} := by
      conv_lhs => rw [hA]
      rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne => Set.disjoint_singleton.mpr hne)
        (fun z _ => measurableSet_singleton z)]
    rw [hsum, ENNReal.toReal_sum (fun z _ => measure_ne_top P {z}), Finset.sum_filter,
      Fintype.sum_prod_type]
  apply le_antisymm
  · refine iSup₂_le fun A _ => ?_
    rw [hmeas_sum ρ₁ A, hmeas_sum ρ₂ A, ← Finset.sum_sub_distrib]
    have hinner_abs : ∀ x : X,
        |(∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
          (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0)| ≤
          if f₁ x ≠ f₂ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0 := by
      intro x
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ y : Y,
          (if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
            (if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0) =
          (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
            ((if (x, y) ∈ A ∧ y = f₁ x then (1 : ℝ) else 0) -
              (if (x, y) ∈ A ∧ y = f₂ x then 1 else 0)) := by
        intro y
        by_cases hA : (x, y) ∈ A
        · simp only [hA, ↓reduceIte, true_and, hpt_diff x y]
        · simp [hA]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hs1 : ∑ y : Y, (if (x, y) ∈ A ∧ y = f₁ x then (1 : ℝ) else 0) =
          if (x, f₁ x) ∈ A then 1 else 0 := by
        have h1 : ∀ y : Y, (if (x, y) ∈ A ∧ y = f₁ x then (1 : ℝ) else 0) =
            if y = f₁ x then (if (x, f₁ x) ∈ A then (1 : ℝ) else 0) else 0 := by
          intro y; by_cases hy : y = f₁ x <;> simp [hy]
        simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs2 : ∑ y : Y, (if (x, y) ∈ A ∧ y = f₂ x then (1 : ℝ) else 0) =
          if (x, f₂ x) ∈ A then 1 else 0 := by
        have h1 : ∀ y : Y, (if (x, y) ∈ A ∧ y = f₂ x then (1 : ℝ) else 0) =
            if y = f₂ x then (if (x, f₂ x) ∈ A then (1 : ℝ) else 0) else 0 := by
          intro y; by_cases hy : y = f₂ x <;> simp [hy]
        simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs1, hs2]
      by_cases hfx : f₁ x = f₂ x
      · simp [hfx]
      · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte, abs_mul,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hXpos.le) h1η_nn)]
        have h1 : |(if (x, f₁ x) ∈ A then (1 : ℝ) else 0) -
            (if (x, f₂ x) ∈ A then 1 else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        nlinarith [mul_nonneg (inv_nonneg.mpr hXpos.le) h1η_nn]
    have habs : |∑ x : X, ((∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
          (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0))| ≤
        (1 - η.toReal) * disagreeFrac f₁ f₂ := by
      calc |∑ x : X, ((∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
              (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0))|
          ≤ ∑ x : X, |(∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
              (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X, (if f₁ x ≠ f₂ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0) :=
            Finset.sum_le_sum fun x _ => hinner_abs x
        _ = (disagreeCount f₁ f₂ : ℝ) * ((Fintype.card X : ℝ)⁻¹ * (1 - η.toReal)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
        _ = (1 - η.toReal) * disagreeFrac f₁ f₂ := by
            unfold disagreeFrac; field_simp [hXpos.ne']
    exact ENNReal.ofReal_le_ofReal habs
  · let A : Set (X × Y) := {z | z.2 = f₁ z.1 ∧ f₁ z.1 ≠ f₂ z.1}
    have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
    have hdiff : (ρ₁ A).toReal - (ρ₂ A).toReal = (1 - η.toReal) * disagreeFrac f₁ f₂ := by
      rw [hmeas_sum ρ₁ A, hmeas_sum ρ₂ A, ← Finset.sum_sub_distrib]
      trans (∑ x : X, if f₁ x ≠ f₂ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        by_cases hfx : f₁ x = f₂ x
        · simp only [ne_eq, hfx, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hnotA : (x, y) ∉ A := by simp [A, hfx]
          simp [hnotA]
        · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte]
          have hterm : ∀ y : Y,
              (if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
                (if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0) =
              if y = f₁ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0 := by
            intro y
            by_cases hy : y = f₁ x
            · subst hy
              have hmem : (x, f₁ x) ∈ A := ⟨rfl, hfx⟩
              simp [hmem, hpt_diff x (f₁ x), hfx]
            · have hnotA : (x, y) ∉ A := fun h => hy h.1
              simp [hnotA, hy]
          trans (∑ y : Y, if y = f₁ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0)
          · refine Finset.sum_congr rfl fun y _ => ?_
            convert hterm y
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (disagreeCount f₁ f₂ : ℝ) * ((Fintype.card X : ℝ)⁻¹ * (1 - η.toReal)) = _
        unfold disagreeFrac
        field_simp [hXpos.ne']
    have hnn : 0 ≤ (1 - η.toReal) * disagreeFrac f₁ f₂ :=
      mul_nonneg h1η_nn (disagreeFrac_nonneg f₁ f₂)
    calc ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂)
        = ENNReal.ofReal |(ρ₁ A).toReal - (ρ₂ A).toReal| := by
          rw [hdiff, abs_of_nonneg hnn]
      _ ≤ OpenTheory.Probability.tvDist ρ₁ ρ₂ :=
          OpenTheory.Probability.abs_measure_real_sub_le_tvDist ρ₁ ρ₂ hA_meas

/-- **`n`-sample TV upper bound under `GuardedSymmetricLabelNoise`:**
`tvDist (sampleLaw ρ₁ n) (sampleLaw ρ₂ n) ≤ n * (1 - η) * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_tvDist_le {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η) (n : ℕ) :
    OpenTheory.Probability.tvDist
        (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
        (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n) ≤
      ENNReal.ofReal ((n : ℝ) * (1 - η.toReal) * disagreeFrac f₁ f₂) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) := inferInstance
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) := inferInstance
  calc OpenTheory.Probability.tvDist
          (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
          (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n)
      ≤ (n : ℝ≥0∞) * OpenTheory.Probability.tvDist
          ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁)
          ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) :=
        OpenTheory.Foundations.Probability.tvDist_pi_const_le _ _ n
    _ = (n : ℝ≥0∞) * ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂) := by
        rw [symLabelNoise_tvDist_eq hG₁ hG₂]
    _ = ENNReal.ofReal ((n : ℝ) * (1 - η.toReal) * disagreeFrac f₁ f₂) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]

/-- **Subadditivity / tensorization of KL divergence for product measures:**
`klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ klDiv μ₁ ν₁ + klDiv μ₂ ν₂`. -/
theorem klDiv_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    InformationTheory.klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      InformationTheory.klDiv μ₁ ν₁ + InformationTheory.klDiv μ₂ ν₂ := by
  have : IsMarkovKernel (Kernel.const α μ₂) := ⟨fun _ => inferInstance⟩
  have : IsMarkovKernel (Kernel.const α ν₂) := ⟨fun _ => inferInstance⟩
  have : IsMarkovKernel (Kernel.const β μ₁) := ⟨fun _ => inferInstance⟩
  rw [← Measure.compProd_const (μ := μ₁) (ν := μ₂),
    ← Measure.compProd_const (μ := ν₁) (ν := ν₂),
    InformationTheory.klDiv_compProd_eq_add μ₁ ν₁ (Kernel.const α μ₂) (Kernel.const α ν₂)]
  refine add_le_add le_rfl ?_
  rw [Measure.compProd_const, Measure.compProd_const,
    ← Measure.prod_swap (μ := μ₂) (ν := μ₁), ← Measure.prod_swap (μ := ν₂) (ν := μ₁)]
  calc InformationTheory.klDiv ((μ₂.prod μ₁).map Prod.swap) ((ν₂.prod μ₁).map Prod.swap)
      ≤ InformationTheory.klDiv (μ₂.prod μ₁) (ν₂.prod μ₁) :=
        InformationTheory.klDiv_map_le (μ₂.prod μ₁) (ν₂.prod μ₁) measurable_swap
    _ = InformationTheory.klDiv (μ₂ ⊗ₘ Kernel.const β μ₁) (ν₂ ⊗ₘ Kernel.const β μ₁) := by
        rw [Measure.compProd_const, Measure.compProd_const]
    _ = InformationTheory.klDiv μ₂ ν₂ :=
        InformationTheory.klDiv_compProd_left μ₂ ν₂ (Kernel.const β μ₁)

/-- **`n`-sample IID KL tensorization bound:**
`klDiv (sampleLaw μ n) (sampleLaw ν n) ≤ n * klDiv μ ν`. -/
theorem klDiv_sampleLaw_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    InformationTheory.klDiv
        (StatLean.StatisticalLearning.sampleLaw μ n)
        (StatLean.StatisticalLearning.sampleLaw ν n) ≤
      (n : ℝ≥0∞) * InformationTheory.klDiv μ ν := by
  unfold StatLean.StatisticalLearning.sampleLaw
  induction n with
  | zero =>
    have heq : Measure.pi (fun _ : Fin 0 => μ) = Measure.pi (fun _ : Fin 0 => ν) := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
        rw [huniv, measure_univ, measure_univ]
    rw [heq, InformationTheory.klDiv_self]; simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0
    have hmpμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm e
    have hmpν := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm e
    have hmapμ : (μ.prod (Measure.pi fun _ : Fin k => μ)).map e.symm =
        Measure.pi (fun _ : Fin (k + 1) => μ) := by
      simpa [e, Fin.succAbove_zero] using hmpμ.map_eq
    have hmapν : (ν.prod (Measure.pi fun _ : Fin k => ν)).map e.symm =
        Measure.pi (fun _ : Fin (k + 1) => ν) := by
      simpa [e, Fin.succAbove_zero] using hmpν.map_eq
    calc InformationTheory.klDiv
            (Measure.pi fun _ : Fin (k + 1) => μ) (Measure.pi fun _ : Fin (k + 1) => ν)
        = InformationTheory.klDiv
            ((μ.prod (Measure.pi fun _ : Fin k => μ)).map e.symm)
            ((ν.prod (Measure.pi fun _ : Fin k => ν)).map e.symm) := by rw [hmapμ, hmapν]
      _ ≤ InformationTheory.klDiv
            (μ.prod (Measure.pi fun _ : Fin k => μ))
            (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
          InformationTheory.klDiv_map_le _ _ e.symm.measurable
      _ ≤ InformationTheory.klDiv μ ν +
            InformationTheory.klDiv
              (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν) :=
          klDiv_prod_le μ ν _ _
      _ ≤ InformationTheory.klDiv μ ν + (k : ℝ≥0∞) * InformationTheory.klDiv μ ν :=
          add_le_add le_rfl ih
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * InformationTheory.klDiv μ ν := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Exact 1-sample KL divergence under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
`klDiv ρ₁ ρ₂ = disagreeFrac f₁ f₂ * (1 - η) * log (1 + |Y| * (1 - η) / η)`. -/
theorem symLabelNoise_klDiv_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) :
    InformationTheory.klDiv
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁)
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) =
      ENNReal.ofReal (disagreeFrac f₁ f₂ * (1 - η.toReal) *
        Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₁
  let ρ₂ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂]; infer_instance
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have h1η_top : 1 - η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  have hXinv_ne0 : (Fintype.card X : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hYinv_ne0 : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hYinv_top : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hρ₂_pos : ∀ z : X × Y, ρ₂ {z} ≠ 0 := by
    rintro ⟨x, y⟩
    dsimp only [ρ₂]
    rw [dataLaw_symLabelNoise_singleton hG₂ x y, symLabelNoise_apply_singleton hG₂ x y]
    refine mul_ne_zero hXinv_ne0 ?_
    intro h0
    have h2 : η * (Fintype.card Y : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).2
    exact mul_ne_zero hη_pos.ne' hYinv_ne0 h2
  have h_ac : ρ₁ ≪ ρ₂ := by
    intro s hs
    have hempty : s = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have hle : ρ₂ {z} ≤ ρ₂ s := measure_mono (Set.singleton_subset_iff.mpr hz)
      rw [hs] at hle
      exact hρ₂_pos z (le_antisymm hle zero_le)
    rw [hempty, measure_empty]
  let g : X × Y → ℝ≥0∞ := fun z => ρ₁ {z} / ρ₂ {z}
  have hwd : ρ₂.withDensity g = ρ₁ := by
    refine Measure.ext_of_singleton fun z => ?_
    rw [withDensity_apply _ (measurableSet_singleton z),
      ← lintegral_indicator (measurableSet_singleton z), lintegral_fintype]
    have hterm : ∀ w : X × Y, ({z} : Set (X × Y)).indicator g w * ρ₂ {w} =
        if w = z then g z * ρ₂ {z} else 0 := by
      intro w; by_cases hw : w = z <;> simp [hw]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ENNReal.div_mul_cancel (hρ₂_pos z) (measure_ne_top ρ₂ {z})
  have hrn : ρ₁.rnDeriv ρ₂ =ᵐ[ρ₂] g := by
    rw [← hwd]
    exact Measure.rnDeriv_withDensity ρ₂ (measurable_of_countable g)
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h_ac]
  have hcongr : ∫⁻ z, ENNReal.ofReal (klFun (ρ₁.rnDeriv ρ₂ z).toReal) ∂ρ₂ =
      ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂ρ₂ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with z hz
    rw [hz]
  rw [hcongr, lintegral_fintype]
  have htoReal_sum :
      ∑ z : X × Y, ENNReal.ofReal (klFun (g z).toReal) * ρ₂ {z} =
        ENNReal.ofReal (∑ z : X × Y, klFun (g z).toReal * (ρ₂ {z}).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ =>
      mul_nonneg (klFun_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.ofReal_mul (klFun_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (measure_ne_top ρ₂ {z})]
  rw [htoReal_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  set a : ℝ := (1 - η.toReal) + η.toReal / (Fintype.card Y : ℝ)
  set b : ℝ := η.toReal / (Fintype.card Y : ℝ)
  have hb_pos : 0 < b := div_pos hηR_pos hYpos
  have ha_pos : 0 < a := by dsimp only [a, b]; linarith
  have hab_ratio : a / b = 1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal := by
    dsimp only [a, b]
    field_simp [hYpos.ne', hηR_pos.ne']
    ring
  have hκ_toReal : ∀ {κ : Kernel X Y} {f : X → Y} (hG : GuardedSymmetricLabelNoise κ f η)
      (x : X) (y : Y),
      (κ x {y}).toReal = if y = f x then a else b := by
    intro κ f hG x y
    rw [symLabelNoise_apply_singleton hG x y,
      ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hYinv_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hG.eta_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hy : y = f x
    · simp only [hy, ↓reduceIte, ENNReal.toReal_one, mul_one, a, div_eq_mul_inv]
    · simp only [hy, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add, b, div_eq_mul_inv]
  have hρ_toReal : ∀ {κ : Kernel X Y} {f : X → Y} (hG : GuardedSymmetricLabelNoise κ f η)
      (x : X) (y : Y),
      (((uniformOn (Set.univ : Set X)) ⊗ₘ κ) {(x, y)}).toReal =
        (Fintype.card X : ℝ)⁻¹ * (if y = f x then a else b) := by
    intro κ f hG x y
    rw [dataLaw_symLabelNoise_singleton hG x y, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, hκ_toReal hG x y]
  have hg_toReal : ∀ (x : X) (y : Y),
      (g (x, y)).toReal = (if y = f₁ x then a else b) / (if y = f₂ x then a else b) := by
    intro x y
    dsimp only [g, ρ₁, ρ₂]
    rw [ENNReal.toReal_div, hρ_toReal hG₁ x y, hρ_toReal hG₂ x y]
    field_simp [hXpos.ne']
  have hslice : ∀ x : X,
      ∑ y : Y, klFun (g (x, y)).toReal * (ρ₂ {(x, y)}).toReal =
        if f₁ x ≠ f₂ x then
          (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
            Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)
        else 0 := by
    intro x
    by_cases hfx : f₁ x = f₂ x
    · simp only [ne_eq, hfx, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hg_toReal x y, hfx]
      have hdiv : (if y = f₂ x then a else b) / (if y = f₂ x then a else b) = 1 :=
        div_self (by split_ifs <;> positivity)
      rw [hdiv, klFun_one, zero_mul]
    · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte]
      have hsub : ({f₁ x, f₂ x} : Finset Y) ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ y ∈ (Finset.univ : Finset Y), y ∉ ({f₁ x, f₂ x} : Finset Y) →
          klFun (g (x, y)).toReal * (ρ₂ {(x, y)}).toReal = 0 := by
        intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [hg_toReal x y, hy.1, hy.2, ↓reduceIte, div_self hb_pos.ne', klFun_one, zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hfx,
        hg_toReal x (f₁ x), hg_toReal x (f₂ x),
        show (ρ₂ {(x, f₁ x)}).toReal = (Fintype.card X : ℝ)⁻¹ * b by
          dsimp only [ρ₂]; simp only [hρ_toReal hG₂ x (f₁ x), hfx, ↓reduceIte],
        show (ρ₂ {(x, f₂ x)}).toReal = (Fintype.card X : ℝ)⁻¹ * a by
          dsimp only [ρ₂]; simp only [hρ_toReal hG₂ x (f₂ x), ↓reduceIte]]
      simp only [hfx, Ne.symm hfx, ↓reduceIte]
      unfold klFun
      have hlog_inv : Real.log (b / a) = -Real.log (a / b) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      have hcomb : (a / b * Real.log (a / b) + 1 - a / b) * ((Fintype.card X : ℝ)⁻¹ * b) +
          (b / a * -Real.log (a / b) + 1 - b / a) * ((Fintype.card X : ℝ)⁻¹ * a) =
          (Fintype.card X : ℝ)⁻¹ * (a - b) * Real.log (a / b) := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hcomb, hab_ratio]
      have hab_sub : a - b = 1 - η.toReal := by dsimp only [a, b]; ring
      rw [hab_sub]
  simp_rw [hslice, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (disagreeCount f₁ f₂ : ℝ) *
    ((Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
      Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)) = _
  unfold disagreeFrac
  field_simp [hXpos.ne']

/-- **Chi-squared 1-sample KL upper bound under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
`klDiv ρ₁ ρ₂ ≤ (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_klDiv_le {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) :
    InformationTheory.klDiv
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁)
        ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) ≤
      ENNReal.ofReal
        (((Fintype.card Y : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) := by
  rw [symLabelNoise_klDiv_eq hG₁ hG₂ hη_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu_nn : 0 ≤ (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal := by positivity
  have hlog_le : Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal) ≤
      (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal := by
    have h := Real.log_le_sub_one_of_pos
      (by linarith : 0 < 1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)
    linarith
  calc disagreeFrac f₁ f₂ * (1 - η.toReal) *
          Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)
      ≤ disagreeFrac f₁ f₂ * (1 - η.toReal) *
          ((Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal) :=
        mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (disagreeFrac_nonneg f₁ f₂) h1η_nn)
    _ = ((Fintype.card Y : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂ := by ring

/-- **`n`-sample KL upper bound under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
`klDiv (sampleLaw ρ₁ n) (sampleLaw ρ₂ n) ≤ n * (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_sampleLaw_klDiv_le {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) (n : ℕ) :
    InformationTheory.klDiv
        (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
        (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n) ≤
      ENNReal.ofReal ((n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
        (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) := inferInstance
  have : IsProbabilityMeasure ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) := inferInstance
  calc InformationTheory.klDiv
          (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
          (StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n)
      ≤ (n : ℝ≥0∞) * InformationTheory.klDiv
          ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁)
          ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) := klDiv_sampleLaw_le _ _ n
    _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal
          (((Fintype.card Y : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) :=
        mul_le_mul_of_nonneg_left (symLabelNoise_klDiv_le hG₁ hG₂ hη_pos) zero_le
    _ = ENNReal.ofReal ((n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
          (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; ring

/-- **KL Le Cam two-point minimax lower bound under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
whenever `n * (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂ ≤ 1 / 2`, every estimator `A` suffers:
1. exact-recovery error `≥ 1 / 4` (for `f₁ ≠ f₂`),
2. expected `0-1` disagreement `≥ disagreeFrac f₁ f₂ / 4`, and
3. expected excess `0-1` risk `≥ (1 - η) * disagreeFrac f₁ f₂ / 4`. -/
theorem symLabelNoise_leCam_kl_lower_bound {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) (hne : f₁ ≠ f₂) {n : ℕ}
    (hn_small : (n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
      (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂ ≤ 1 / 2)
    (A : (Fin n → X × Y) → (X → Y)) :
    ENNReal.ofReal (1 / 4) ≤
      max (StatLean.StatisticalLearning.sampleLaw
            ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n {d | A d ≠ f₁})
          (StatLean.StatisticalLearning.sampleLaw
            ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n {d | A d ≠ f₂}) ∧
    ENNReal.ofReal (disagreeFrac f₁ f₂ / 4) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₁)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₂)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n) ∧
    ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 4) ≤
      max (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) zeroOnePointLoss f₁)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) zeroOnePointLoss f₂)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₁
  let ρ₂ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂]; infer_instance
  let S₁ := StatLean.StatisticalLearning.sampleLaw ρ₁ n
  let S₂ := StatLean.StatisticalLearning.sampleLaw ρ₂ n
  have : IsProbabilityMeasure S₁ := by
    dsimp only [S₁, StatLean.StatisticalLearning.sampleLaw]; infer_instance
  have : IsProbabilityMeasure S₂ := by
    dsimp only [S₂, StatLean.StatisticalLearning.sampleLaw]; infer_instance
  have hkl_le := symLabelNoise_sampleLaw_klDiv_le hG₁ hG₂ hη_pos n
  have hkl_ne_top : InformationTheory.klDiv S₁ S₂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_real : (InformationTheory.klDiv S₁ S₂).toReal ≤ 1 / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    have hnn : 0 ≤ (n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
        (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂ := by
      have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
      have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
      have hdn := disagreeFrac_nonneg f₁ f₂
      positivity
    rw [ENNReal.toReal_ofReal hnn] at h1
    exact h1.trans hn_small
  have hsqrt_le : Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2) ≤ 1 / 2 := by
    calc Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have h1sub : ENNReal.ofReal (1 / 2) ≤
      1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2)) := by
    have hsub := tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hsqrt_le) (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num
    rwa [hid] at hsub
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  refine ⟨?_, ?_, ?_⟩
  · let L₁ : (X → Y) → ℝ := fun g => if g = f₁ then 0 else 1
    let L₂ : (X → Y) → ℝ := fun g => if g = f₂ then 0 else 1
    have hsep : ∀ g, (1 : ℝ) ≤ L₁ g + L₂ g := by
      intro g; dsimp only [L₁, L₂]
      by_cases h1 : g = f₁
      · simp [h1, hne]
      · split_ifs <;> norm_num
    have hlc := OpenTheory.Probability.leCam_two_point_kl S₁ S₂ hkl_ne_top
      (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ = S₁ {d | A d ≠ f₁} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) = ({d | A d ≠ f₁} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = f₁ <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ = S₂ {d | A d ≠ f₂} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) = ({d | A d ≠ f₂} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = f₂ <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rw [hint1, hint2] at hlc
    calc ENNReal.ofReal (1 / 4)
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (1 / 2) *
            (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2))) := by
          gcongr
      _ ≤ max (S₁ {d | A d ≠ f₁}) (S₂ {d | A d ≠ f₂}) := hlc
  · have hsep : ∀ g, disagreeFrac f₁ f₂ ≤ disagreeFrac g f₁ + disagreeFrac g f₂ := fun g =>
      disagreeFrac_triangle f₁ f₂ g
    have hlc := OpenTheory.Probability.leCam_two_point_kl S₁ S₂ hkl_ne_top (h := A)
      (L₁ := fun g => disagreeFrac g f₁) (L₂ := fun g => disagreeFrac g f₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    calc ENNReal.ofReal (disagreeFrac f₁ f₂ / 4)
        = ENNReal.ofReal (disagreeFrac f₁ f₂ / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by linarith [disagreeFrac_nonneg f₁ f₂])]; congr 1; ring
      _ ≤ ENNReal.ofReal (disagreeFrac f₁ f₂ / 2) *
            (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2))) := by
          gcongr
      _ ≤ max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₁) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₂) ∂S₂) := hlc
  · have hsep : ∀ g, (1 - η.toReal) * disagreeFrac f₁ f₂ ≤
        (StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss g -
          StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss f₁) +
        (StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss g -
          StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss f₂) := by
      intro g
      rw [symLabelNoise_zeroOne_risk_eq hG₁ g, symLabelNoise_zeroOne_risk_target hG₁,
        symLabelNoise_zeroOne_risk_eq hG₂ g, symLabelNoise_zeroOne_risk_target hG₂]
      have htri := disagreeFrac_triangle f₁ f₂ g
      nlinarith
    have hlc := OpenTheory.Probability.leCam_two_point_kl S₁ S₂ hkl_ne_top (h := A)
      (L₁ := fun g => StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss g -
        StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss f₁)
      (L₂ := fun g => StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss g -
        StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss f₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hnn : 0 ≤ (1 - η.toReal) * disagreeFrac f₁ f₂ / 2 :=
      div_nonneg (mul_nonneg h1η_nn (disagreeFrac_nonneg f₁ f₂)) (by norm_num)
    calc ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 4)
        = ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul hnn]; congr 1; ring
      _ ≤ ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 2) *
            (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2))) := by
          gcongr
      _ ≤ max (∫⁻ d, ENNReal.ofReal
                (StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss (A d) -
                  StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss f₁) ∂S₁)
              (∫⁻ d, ENNReal.ofReal
                (StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss (A d) -
                  StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss f₂) ∂S₂) := hlc

/-- **TV Le Cam two-point minimax lower bound under `GuardedSymmetricLabelNoise` (all `η ≤ 1`,
including `η = 0`):** whenever `n * (1 - η) * disagreeFrac f₁ f₂ ≤ 1 / 2`, every estimator `A`
suffers expected `0-1` disagreement `≥ disagreeFrac f₁ f₂ / 4` and expected excess risk
`≥ (1 - η) * disagreeFrac f₁ f₂ / 4`. -/
theorem symLabelNoise_leCam_tv_lower_bound {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η) {n : ℕ}
    (hn_small : (n : ℝ) * (1 - η.toReal) * disagreeFrac f₁ f₂ ≤ 1 / 2)
    (A : (Fin n → X × Y) → (X → Y)) :
    ENNReal.ofReal (disagreeFrac f₁ f₂ / 4) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₁)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₂)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ κ₂) n) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₁
  let ρ₂ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂]; infer_instance
  let S₁ := StatLean.StatisticalLearning.sampleLaw ρ₁ n
  let S₂ := StatLean.StatisticalLearning.sampleLaw ρ₂ n
  have : IsProbabilityMeasure S₁ := by
    dsimp only [S₁, StatLean.StatisticalLearning.sampleLaw]; infer_instance
  have : IsProbabilityMeasure S₂ := by
    dsimp only [S₂, StatLean.StatisticalLearning.sampleLaw]; infer_instance
  have htv_le : OpenTheory.Probability.tvDist S₁ S₂ ≤ ENNReal.ofReal (1 / 2) :=
    (symLabelNoise_tvDist_le hG₁ hG₂ n).trans (ENNReal.ofReal_le_ofReal hn_small)
  have h1sub : ENNReal.ofReal (1 / 2) ≤ 1 - OpenTheory.Probability.tvDist S₁ S₂ := by
    have hsub := tsub_le_tsub_left htv_le (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num
    rwa [hid] at hsub
  have hlc := OpenTheory.Probability.leCam_two_point_tv S₁ S₂ (h := A)
    (L₁ := fun g => disagreeFrac g f₁) (L₂ := fun g => disagreeFrac g f₂)
    (measurable_of_countable _) (measurable_of_countable _)
    (fun g => disagreeFrac_triangle f₁ f₂ g)
  calc ENNReal.ofReal (disagreeFrac f₁ f₂ / 4)
      = ENNReal.ofReal (disagreeFrac f₁ f₂ / 2) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (by linarith [disagreeFrac_nonneg f₁ f₂])]; congr 1; ring
    _ ≤ ENNReal.ofReal (disagreeFrac f₁ f₂ / 2) * (1 - OpenTheory.Probability.tvDist S₁ S₂) := by
        gcongr
    _ ≤ max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₁) ∂S₁)
            (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₂) ∂S₂) := hlc

end TVAndKL

/-! ## `TheoremFamily` Export -/

/-- Bundled symmetric-label-noise two-point minimax lower-bound instance. -/
structure SymNoiseTwoPointInstance (X Y : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (n : ℕ) where
  κ₁ : Kernel X Y
  κ₂ : Kernel X Y
  f₁ : X → Y
  f₂ : X → Y
  η : ℝ≥0∞

/-- `TheoremFamily`: sharp KL Le Cam two-point minimax lower bound under
`GuardedSymmetricLabelNoise`. -/
def symLabelNoise_leCam_kl_family (X Y : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (n : ℕ) :
    TheoremFamily (SymNoiseTwoPointInstance X Y n) where
  region := {I | GuardedSymmetricLabelNoise I.κ₁ I.f₁ I.η ∧
    GuardedSymmetricLabelNoise I.κ₂ I.f₂ I.η ∧
    0 < I.η ∧ I.f₁ ≠ I.f₂ ∧
    (n : ℝ) * ((Fintype.card Y : ℝ) / I.η.toReal) *
      (1 - I.η.toReal) ^ 2 * disagreeFrac I.f₁ I.f₂ ≤ 1 / 2}
  conclusion := fun I => ∀ A : (Fin n → X × Y) → (X → Y),
    ENNReal.ofReal (disagreeFrac I.f₁ I.f₂ / 4) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) I.f₁)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ I.κ₁) n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) I.f₂)
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set X)) ⊗ₘ I.κ₂) n)
  family := .limits
  signature := {
    observable := .sampleOrQueryComplexity
    operator := .valueBound
    quantifier := .minimax
    modality := .lower
  }
  proved := fun _ ⟨hG₁, hG₂, hη, hne, hsmall⟩ A =>
    (symLabelNoise_leCam_kl_lower_bound hG₁ hG₂ hη hne hsmall A).2.1

end OpenTheory.Theorems.Limits.SymmetricLabelNoise
