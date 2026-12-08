import Theorems.Limits.SymmetricLabelNoise
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-!
# Generalization & Sample Complexity Under Guarded Symmetric Label Noise

Layer 5 (`Theorems.Generalization.SymmetricLabelNoise`) upward lift of task-agnostic finite-class
ERM PAC generalization and sample-complexity upper bounds under
`Assumptions.World.Task.GuardedSymmetricLabelNoise` (`η < 1`) over arbitrary finite nonempty
input and label spaces `[Fintype X] [Nonempty X]`, `[Fintype Y] [Nonempty Y]`:

* `symLabelNoise_minEmpErr_pac_bound`: for any finite class `H` containing `f*` and any empirical
  `0-1` risk minimizer `erm` over `H`,
  `Pr[disagreeFrac (erm d) f* > ε] ≤ 2 * |H| * exp (-n * (1 - η)² * ε² / 2)`;
* `symLabelNoise_minEmpErr_sample_complexity`: explicit
  `n ≥ (2 / ((1 - η)² ε²)) * log (2 |H| / δ)` sample complexity guaranteeing
  `Pr[disagreeFrac (erm d) f* > ε] ≤ δ`;
* `symLabelNoise_noiseless_pac_bound`: `η = 0` deterministic-task specialization;
* `TheoremFamily` exports (`symLabelNoise_erm_pac_family`, `symLabelNoise_noiseless_erm_family`)
  and kernel-checked dominance edge `symLabelNoise_erm_dominates_noiseless`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World
open OpenTheory.Assumptions.World.Task
open OpenTheory.Problems
open OpenTheory.Theorems.Limits.SymmetricLabelNoise
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Generalization.SymmetricLabelNoise

/-! ## Finite-Class ERM PAC & Sample-Complexity Upper Bounds Under Symmetric Label Noise -/

/-- **Finite-class ERM PAC bound under `GuardedSymmetricLabelNoise` (`η < 1`):**
for any finite class `H` containing `fstar` and any empirical `0-1` risk minimizer `erm` over `H`,
`Pr[disagreeFrac (erm d) fstar > ε] ≤ 2 * |H| * exp (-n * (1 - η)² * ε² / 2)`. -/
theorem symLabelNoise_minEmpErr_pac_bound {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) (hη : η < 1)
    (H : Finset (X → Y)) (hfstar : fstar ∈ H)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (erm : (Fin n → X × Y) → (X → Y))
    (herm_mem : ∀ d, erm d ∈ H)
    (herm_min : ∀ d, ∀ h ∈ H,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) n
        {d | ε < disagreeFrac (erm d) fstar} ≤
      ENNReal.ofReal (2 * (H.card : ℝ) * Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)) := by
  have : IsMarkovKernel κ := hG.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ := (uniformOn (Set.univ : Set X)) ⊗ₘ κ
  have : IsProbabilityMeasure ρ := by dsimp only [ρ]; infer_instance
  have hη_lt1 : η.toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hη) ENNReal.one_ne_top).mpr hη
    rwa [ENNReal.toReal_one] at h
  have h1η_pos : 0 < 1 - η.toReal := sub_pos.mpr hη_lt1
  let t : ℝ := (1 - η.toReal) * ε / 2
  have ht_pos : 0 < t := by positivity
  have hsub : {d : Fin n → X × Y | ε < disagreeFrac (erm d) fstar} ⊆
      {d : Fin n → X × Y | ∃ h ∈ H, t <
        |StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h -
          StatLean.StatisticalLearning.risk ρ zeroOnePointLoss h|} := by
    intro d hd
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    have h1 := hnot (erm d) (herm_mem d)
    have h2 := hnot fstar hfstar
    have hmin := herm_min d fstar hfstar
    have hdiff_le : StatLean.StatisticalLearning.risk ρ zeroOnePointLoss (erm d) -
        StatLean.StatisticalLearning.risk ρ zeroOnePointLoss fstar ≤ 2 * t := by
      have ha : StatLean.StatisticalLearning.risk ρ zeroOnePointLoss (erm d) -
          StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤ t := by
        linarith [(abs_le.mp h1).1]
      have hb : StatLean.StatisticalLearning.empRisk zeroOnePointLoss d fstar -
          StatLean.StatisticalLearning.risk ρ zeroOnePointLoss fstar ≤ t := by
        linarith [(abs_le.mp h2).2]
      linarith
    have hexcess : StatLean.StatisticalLearning.risk ρ zeroOnePointLoss (erm d) -
        StatLean.StatisticalLearning.risk ρ zeroOnePointLoss fstar =
        (1 - η.toReal) * disagreeFrac (erm d) fstar := by
      rw [symLabelNoise_zeroOne_risk_eq hG (erm d), symLabelNoise_zeroOne_risk_target hG]
      ring
    rw [hexcess] at hdiff_le
    have h2t : 2 * t = (1 - η.toReal) * ε := by dsimp only [t]; ring
    rw [h2t] at hdiff_le
    have hle_ε : disagreeFrac (erm d) fstar ≤ ε := (mul_le_mul_iff_right₀ h1η_pos).mp hdiff_le
    linarith [show ε < disagreeFrac (erm d) fstar from hd]
  have huc := StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le
    (D := ρ) (ℓ := zeroOnePointLoss) H
    (fun h _ z => by unfold zeroOnePointLoss; split_ifs <;> constructor <;> norm_num)
    (fun h _ => measurable_of_countable _) hn ht_pos
  have hexp_eq : -2 * (n : ℝ) * t ^ 2 = -(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2 := by
    dsimp only [t]; ring
  rw [hexp_eq] at huc
  exact (measure_mono hsub).trans huc

/-- **Sample-complexity corollary (`O(log(|H| / δ) / ((1 - η)² ε²))`) under
`GuardedSymmetricLabelNoise`:** whenever `n ≥ (2 / ((1 - η)² ε²)) * log (2 * |H| / δ)`,
min-empirical-error ERM achieves `disagreeFrac (erm d) fstar ≤ ε` with probability `≥ 1 - δ`. -/
theorem symLabelNoise_minEmpErr_sample_complexity {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) (hη : η < 1)
    (H : Finset (X → Y)) (hfstar : fstar ∈ H)
    {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : (2 / ((1 - η.toReal) ^ 2 * ε ^ 2)) * Real.log (2 * (H.card : ℝ) / δ) ≤ (n : ℝ))
    (erm : (Fin n → X × Y) → (X → Y))
    (herm_mem : ∀ d, erm d ∈ H)
    (herm_min : ∀ d, ∀ h ∈ H,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) n
        {d | ε < disagreeFrac (erm d) fstar} ≤
      ENNReal.ofReal δ := by
  have hη_lt1 : η.toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hη) ENNReal.one_ne_top).mpr hη
    rwa [ENNReal.toReal_one] at h
  have h1η_pos : 0 < 1 - η.toReal := sub_pos.mpr hη_lt1
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fstar, hfstar⟩)
  refine (symLabelNoise_minEmpErr_pac_bound hG hη H hfstar hn hε erm herm_mem herm_min).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hden_pos : 0 < (1 - η.toReal) ^ 2 * ε ^ 2 := by positivity
  have hlog_le : Real.log (2 * (H.card : ℝ) / δ) ≤ (n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsample hden_pos.le
    have hcancel : (2 / ((1 - η.toReal) ^ 2 * ε ^ 2)) * Real.log (2 * (H.card : ℝ) / δ) *
        ((1 - η.toReal) ^ 2 * ε ^ 2) = 2 * Real.log (2 * (H.card : ℝ) / δ) := by
      field_simp [hden_pos.ne']
    linarith
  calc 2 * (H.card : ℝ) * Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)
      ≤ 2 * (H.card : ℝ) * Real.exp (-Real.log (2 * (H.card : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = 2 * (H.card : ℝ) * (Real.exp (Real.log (2 * (H.card : ℝ) / δ)))⁻¹ := by rw [Real.exp_neg]
    _ = 2 * (H.card : ℝ) * (2 * (H.card : ℝ) / δ)⁻¹ := by
        rw [Real.exp_log (div_pos (by positivity) hδ)]
    _ = δ := by field_simp [hH_pos.ne', hδ.ne']

/-- Every deterministic task kernel `Task.Deterministic κ fstar` is a special case of
`GuardedSymmetricLabelNoise κ fstar 0`. -/
theorem deterministic_guardedSymmetricLabelNoise_zero {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    {κ : Kernel X Y} {fstar : X → Y} (hdet : Task.Deterministic κ fstar) :
    GuardedSymmetricLabelNoise κ fstar 0 where
  symmetricLabelNoise := fun x => by simp [hdet x]
  eta_le_one := zero_le_one

/-- Noiseless (`η = 0`) finite-class ERM PAC corollary obtained directly from
`symLabelNoise_minEmpErr_pac_bound`. -/
theorem symLabelNoise_noiseless_pac_bound {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} (hdet : Task.Deterministic κ fstar)
    (H : Finset (X → Y)) (hfstar : fstar ∈ H)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (erm : (Fin n → X × Y) → (X → Y))
    (herm_mem : ∀ d, erm d ∈ H)
    (herm_min : ∀ d, ∀ h ∈ H,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ κ) n
        {d | ε < disagreeFrac (erm d) fstar} ≤
      ENNReal.ofReal (2 * (H.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 2)) := by
  have h := symLabelNoise_minEmpErr_pac_bound (deterministic_guardedSymmetricLabelNoise_zero hdet)
    (zero_lt_one : (0 : ℝ≥0∞) < 1) H hfstar hn hε erm herm_mem herm_min
  simpa using h

/-! ## `TheoremFamily` Exports & Kernel-Checked Dominance (`SymNoise ERM ⪰ Noiseless ERM`) -/

/-- Bundled finite-class ERM instance under symmetric label noise. -/
structure SymNoiseERMInstance (X Y : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (n : ℕ) where
  κ : Kernel X Y
  fstar : X → Y
  η : ℝ≥0∞
  H : Finset (X → Y)
  ε : ℝ
  erm : (Fin n → X × Y) → (X → Y)

/-- `TheoremFamily`: finite-class ERM PAC bound under `GuardedSymmetricLabelNoise` (`η < 1`). -/
def symLabelNoise_erm_pac_family (X Y : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n) :
    TheoremFamily (SymNoiseERMInstance X Y n) where
  region := {I | GuardedSymmetricLabelNoise I.κ I.fstar I.η ∧ I.η < 1 ∧
    I.fstar ∈ I.H ∧ 0 < I.ε ∧
    (∀ d, I.erm d ∈ I.H) ∧
    (∀ d, ∀ h ∈ I.H,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (I.erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h)}
  conclusion := fun I =>
    StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ I.κ) n
        {d | I.ε < disagreeFrac (I.erm d) I.fstar} ≤
      ENNReal.ofReal (2 * (I.H.card : ℝ) * Real.exp (-(n : ℝ) * (1 - I.η.toReal) ^ 2 * I.ε ^ 2 / 2))
  family := .generalization
  signature := {
    observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := fun I ⟨hG, hη, hf, hε, hmem, hmin⟩ =>
    symLabelNoise_minEmpErr_pac_bound hG hη I.H hf hn hε I.erm hmem hmin

/-- `TheoremFamily`: noiseless (`η = 0`, `Task.Deterministic`) finite-class ERM PAC bound. -/
def symLabelNoise_noiseless_erm_family (X Y : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n) :
    TheoremFamily (SymNoiseERMInstance X Y n) where
  region := {I | Task.Deterministic I.κ I.fstar ∧ I.η = 0 ∧
    I.fstar ∈ I.H ∧ 0 < I.ε ∧
    (∀ d, I.erm d ∈ I.H) ∧
    (∀ d, ∀ h ∈ I.H,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (I.erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h)}
  conclusion := fun I =>
    StatLean.StatisticalLearning.sampleLaw ((uniformOn (Set.univ : Set X)) ⊗ₘ I.κ) n
        {d | I.ε < disagreeFrac (I.erm d) I.fstar} ≤
      ENNReal.ofReal (2 * (I.H.card : ℝ) * Real.exp (-(n : ℝ) * I.ε ^ 2 / 2))
  family := .generalization
  signature := {
    observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper
  }
  proved := fun I ⟨hdet, _, hf, hε, hmem, hmin⟩ =>
    symLabelNoise_noiseless_pac_bound hdet I.H hf hn hε I.erm hmem hmin

/-- **Kernel-checked dominance edge:** symmetric-label-noise finite-class ERM strictly
generalizes and dominates noiseless (`η = 0`) finite-class ERM. -/
theorem symLabelNoise_erm_dominates_noiseless (X Y : Type*)
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} (hn : 1 ≤ n) :
    Dominates
      (symLabelNoise_erm_pac_family X Y hn).toClaimSpec
      (symLabelNoise_noiseless_erm_family X Y hn).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨hdet, hη0, hf, hε, hmem, hmin⟩
    refine ⟨?_, ?_, hf, hε, hmem, hmin⟩
    · rw [hη0]; exact deterministic_guardedSymmetricLabelNoise_zero hdet
    · rw [hη0]; exact (zero_lt_one : (0 : ℝ≥0∞) < 1)
  · rintro I ⟨_, hη0, _, _, _, _⟩ hpac
    dsimp only [symLabelNoise_erm_pac_family, symLabelNoise_noiseless_erm_family] at hpac ⊢
    simpa [hη0] using hpac

end OpenTheory.Theorems.Generalization.SymmetricLabelNoise
