import Theorems.Generalization.RidgeRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Perturbation Transfer from Ridge Predictors (`Theorems/Generalization/PredictionGap.lean`)

Layer 5 (`Theorems.Generalization.PredictionGap`) turns any pointwise `δ`-proximity bound between
an arbitrary predictor `p` and the fixed-design ridge predictor `q` into an explicit in-sample MSE
guarantee with an additive `2 δ² / m` perturbation penalty, grounded onto
`Assumptions.World.Sampling.IsotropicNoise`, `Objects.Derived.inSampleDenoisingMSE`, and
`Problems.TheoremFamily`.
-/

noncomputable section

open MeasureTheory OpenTheory.Objects.Derived
open OpenTheory.Assumptions.World.Sampling OpenTheory.Problems
open OpenTheory.Theorems.Generalization.RidgeRisk

namespace OpenTheory.Theorems.Generalization.PredictionGap

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Elementary quadratic perturbation inequality: `‖p - q‖ ≤ δ` implies
`‖p - t‖² ≤ 2 ‖q - t‖² + 2 δ²`. -/
theorem sq_norm_le_double (p q t : E) {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖p - q‖ ≤ δ) :
    ‖p - t‖ ^ 2 ≤ 2 * ‖q - t‖ ^ 2 + 2 * δ ^ 2 := by
  have hsum : (q - t) + (p - q) = p - t := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have htri : ‖p - t‖ ≤ ‖q - t‖ + ‖p - q‖ := by
    rw [← hsum]
    exact norm_add_le _ _
  have hle : ‖p - t‖ ≤ ‖q - t‖ + δ := htri.trans (by linarith)
  have hsq : ‖p - t‖ * ‖p - t‖ ≤ (‖q - t‖ + δ) * (‖q - t‖ + δ) :=
    mul_self_le_mul_self (norm_nonneg _) hle
  have hexp : (‖q - t‖ + δ) * (‖q - t‖ + δ) =
      ‖q - t‖ * ‖q - t‖ + 2 * ‖q - t‖ * δ + δ * δ := by ring
  have hcross : 2 * ‖q - t‖ * δ ≤ ‖q - t‖ * ‖q - t‖ + δ * δ := by
    have hnn := mul_nonneg hδ hδ
    have := sq_nonneg (‖q - t‖ - δ)
    rw [sub_sq] at this
    linarith [hnn]
  rw [sq, sq, sq]
  linarith

variable {d m : ℕ}

/-- In-sample squared error of any predictor within `δ` of the fixed-design ridge predictor under
`Assumptions.World.Sampling.IsotropicNoise`. -/
theorem expected_mse_of_near_ridge (A : Parameters d →L[ℝ] Parameters m)
    (θStar : Parameters d) (lam : ℝ) (hm : 0 < m) (hlam : 0 < lam)
    {μ : Measure (Parameters m)} {σ δ : ℝ} [IsProbabilityMeasure μ]
    (hnoise : IsotropicNoise μ σ) (hδ : 0 ≤ δ)
    (p : Parameters m → Parameters m)
    (hclose : ∀ z, ‖p z - A (ridgeSolution A (A θStar + z) (m : ℝ)⁻¹ lam
      (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam)‖ ≤ δ)
    (hp : Integrable (fun z => ‖p z - A θStar‖ ^ 2) μ)
    (hq : Integrable (fun z => ‖A (ridgeSolution A (A θStar + z) (m : ℝ)⁻¹ lam
      (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam) - A θStar‖ ^ 2) μ) :
    (∫ z, ‖p z - A θStar‖ ^ 2 ∂μ) / m ≤
      2 * ((lam / 4) * ‖θStar‖ ^ 2 +
        σ ^ 2 * degreesOfFreedom A ((m : ℝ)⁻¹) lam
          (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m) +
        2 * δ ^ 2 / m := by
  let q : Parameters m → Parameters m := fun z =>
    A (ridgeSolution A (A θStar + z) (m : ℝ)⁻¹ lam
      (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam)
  have hpoint : ∀ z, ‖p z - A θStar‖ ^ 2 ≤ 2 * ‖q z - A θStar‖ ^ 2 + 2 * δ ^ 2 :=
    fun z => sq_norm_le_double (p z) (q z) (A θStar) hδ (hclose z)
  have hconst : Integrable (fun _ : Parameters m => (2 : ℝ) * δ ^ 2) μ := integrable_const _
  have hupper : Integrable (fun z => 2 * ‖q z - A θStar‖ ^ 2 + 2 * δ ^ 2) μ :=
    (hq.const_mul 2).add hconst
  have hint : ∫ z, ‖p z - A θStar‖ ^ 2 ∂μ ≤
      ∫ z, 2 * ‖q z - A θStar‖ ^ 2 + 2 * δ ^ 2 ∂μ :=
    integral_mono hp hupper hpoint
  rw [integral_add (hq.const_mul 2) hconst, integral_const_mul, integral_const] at hint
  have hprob : μ.real Set.univ = 1 := by simp
  have hsmash : μ.real Set.univ • (2 * δ ^ 2) = 2 * δ ^ 2 := by rw [hprob, one_smul]
  have hmse := fixed_design_mse A θStar lam hm hlam hnoise
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm0]
  have hintq : ∫ z, ‖q z - A θStar‖ ^ 2 ∂μ ≤
      m * ((lam / 4) * ‖θStar‖ ^ 2 +
        σ ^ 2 * degreesOfFreedom A ((m : ℝ)⁻¹) lam
          (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m) := by
    rw [div_le_iff₀ hm0, mul_comm] at hmse
    simpa [q] using hmse
  have htwo : 2 * (∫ z, ‖q z - A θStar‖ ^ 2 ∂μ) ≤
      2 * (m * ((lam / 4) * ‖θStar‖ ^ 2 +
        σ ^ 2 * degreesOfFreedom A ((m : ℝ)⁻¹) lam
          (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m)) :=
    mul_le_mul_of_nonneg_left hintq (by norm_num : (0 : ℝ) ≤ 2)
  calc
    ∫ z, ‖p z - A θStar‖ ^ 2 ∂μ ≤
        2 * (∫ z, ‖q z - A θStar‖ ^ 2 ∂μ) + μ.real Set.univ • (2 * δ ^ 2) := hint
    _ = 2 * (∫ z, ‖q z - A θStar‖ ^ 2 ∂μ) + 2 * δ ^ 2 := by rw [hsmash]
    _ ≤ 2 * (m * ((lam / 4) * ‖θStar‖ ^ 2 +
          σ ^ 2 * degreesOfFreedom A ((m : ℝ)⁻¹) lam
            (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m)) +
        2 * δ ^ 2 := by linarith
    _ = (2 * ((lam / 4) * ‖θStar‖ ^ 2 +
          σ ^ 2 * degreesOfFreedom A ((m : ℝ)⁻¹) lam
            (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m) +
        2 * δ ^ 2 / m) * m := by field_simp [ne_of_gt hm0]

/-- Paired predictor comparison instance (grounding `p` against the fixed-design ridge reference). -/
structure NearRidgePairInstance (d m : ℕ) where
  base : FixedDesignRidgeInstance d m
  p : Parameters m → Parameters m
  δ : ℝ

/-- Admissible region for `expected_mse_of_near_ridge`. -/
def nearRidgePairRegion (d m : ℕ) : Set (NearRidgePairInstance d m) :=
  {s | s.base ∈ fixedDesignRidgeRegion d m ∧ 0 ≤ s.δ ∧
    (∀ (hm : 0 < m) (hlam : 0 < s.base.lam),
      (∀ z, ‖s.p z - s.base.A (ridgeSolution s.base.A (s.base.A s.base.θStar + z) (m : ℝ)⁻¹
        s.base.lam (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam)‖ ≤ s.δ) ∧
      Integrable (fun z => ‖s.p z - s.base.A s.base.θStar‖ ^ 2) s.base.μ ∧
      Integrable (fun z => ‖s.base.A (ridgeSolution s.base.A (s.base.A s.base.θStar + z) (m : ℝ)⁻¹
        s.base.lam (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam) - s.base.A s.base.θStar‖ ^ 2) s.base.μ)}

/-- First-class `TheoremFamily` packaging `expected_mse_of_near_ridge`. -/
def expectedMSENearRidgeFamily (d m : ℕ) : TheoremFamily (NearRidgePairInstance d m) where
  region := nearRidgePairRegion d m
  conclusion := fun s =>
    ∀ (hm : 0 < m) (hlam : 0 < s.base.lam),
      (∫ z, ‖s.p z - s.base.A s.base.θStar‖ ^ 2 ∂s.base.μ) / m ≤
        2 * ((s.base.lam / 4) * ‖s.base.θStar‖ ^ 2 +
          s.base.σ ^ 2 * degreesOfFreedom s.base.A ((m : ℝ)⁻¹) s.base.lam
            (inv_pos.mpr (Nat.cast_pos.mpr hm)) hlam / m) +
          2 * s.δ ^ 2 / m
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .sensitivityShift
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs hm hlam => by
    have : IsProbabilityMeasure s.base.μ := hs.1.2.2.1
    obtain ⟨hclose, hp, hq⟩ := hs.2.2 hm hlam
    exact expected_mse_of_near_ridge s.base.A s.base.θStar s.base.lam hm hlam
      hs.1.2.2.2 hs.2.1 s.p hclose hp hq

end OpenTheory.Theorems.Generalization.PredictionGap
