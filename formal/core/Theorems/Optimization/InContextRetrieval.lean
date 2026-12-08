import Objects.Architecture.Attention
import Objects.Protocol
import Objects.Setup
import Objects.Derived
import Foundations.Probability.MomentEnvelopes
import Theorems.Representation.AttentionAblation
import Theorems.Robustness.AttentionLogitStability
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Training & Margin-Growth Dynamics of In-Context Attention Retrieval

Layer 5 (`Theorems.Optimization.InContextRetrieval`) grounds attention score-alignment dynamics,
bilinear query-key separation, exponential in-context retrieval convergence, step complexity, and
`World.FewShotQKV` population risk bounds onto Layer 1–5 primitives (`Objects.Architecture.Attention`,
`Objects.Protocol.World.FewShotQKV`, `Objects.{Setup,Derived}`, `Foundations.Probability.MomentEnvelopes`,
`Theorems.Representation.AttentionAblation`, `Theorems.Robustness.AttentionLogitStability`,
`Assumptions.Lattice`, and `Problems.{Taxonomy,Guarantees,Dominance}`):

1. **Score Update Dynamics & Linear Logit-Margin Growth**:
   `scoreTensor`, `maskTensor`, `iclRowWeights`, `iclRowOutput`, `scoreStep`, `scoreTrajectory`,
   `logitMargin_after_step`, `logitMargin_trajectory_ge`, and `logitMargin_scoreTensor_trajectory_ge`.
2. **Bilinear Query-Key Gradient Step Separation**:
   `bilinearScore`, `bilinearScore_step_eq`, `bilinearQueryTrajectory`,
   `bilinearScore_trajectory_eq`, `queryStep_score_separation`, and `bilinearQueryStep_margin_growth`.
3. **Exponential Convergence & Step Complexity**:
   `icl_attention_weight_convergence`, `icl_attention_weight_convergence_real_sub`,
   `icl_retrieval_error_exponential_decay`, and `icl_step_complexity_certificate`.
4. **Population Risk on `Population` & Canonical `Objects.Protocol.World.FewShotQKV` / `Objects.Setup`**:
   `icl_pointwise_sq_error_le_oracle`, `icl_population_risk_bound`,
   `fewShotQKV_bilinear_population_risk_bound`, and `fewShotQKV_setup_ennRisk_bound`.
5. **First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges**:
   `scoreMarginStep_theoremFamily`, `bilinearQueryStep_theoremFamily`,
   `scoreMarginStep_dominates_bilinearQueryStep`, `iclRetrievalDecay_theoremFamily`,
   `iclStepComplexity_theoremFamily`, and `fewShotQKVEnnRisk_theoremFamily`.
-/

noncomputable section

open TorchLean TorchLean.Tensor Spec MeasureTheory ProbabilityTheory
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Objects.Architecture.Attention
open OpenTheory.Foundations.Probability.MomentEnvelopes
open OpenTheory.Theorems.Representation.AttentionAblation
open OpenTheory.Theorems.Robustness.AttentionLogitStability
open OpenTheory.Assumptions.Lattice
open OpenTheory.Problems
open scoped BigOperators ENNReal NNReal

namespace OpenTheory.Theorems.Optimization.InContextRetrieval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Bridge Between Function Representation `Fin n → ℝ` and `Tensor ℝ [n]` -/

/-- Convert a function-represented score vector `s : Fin n → ℝ` into a 1D `TorchLean` tensor
`Tensor ℝ [n]`. -/
def scoreTensor {n : ℕ} (s : Fin n → ℝ) : Tensor ℝ [n] :=
  TorchLean.Tensor.Internal.Rep.ofFn (fun idx => s idx.1)

/-- Convert a boolean mask predicate `m : Fin n → Bool` into a 1D `TorchLean` boolean tensor
`Tensor Bool [n]`. -/
def maskTensor {n : ℕ} (m : Fin n → Bool) : Tensor Bool [n] :=
  TorchLean.Tensor.Internal.Rep.ofFn (fun idx => m idx.1)

@[simp] theorem getScalar_scoreTensor {n : ℕ} (s : Fin n → ℝ) (j : Fin n) :
    (scoreTensor s).getScalar j = s j := by
  simp [scoreTensor, getScalar_eq_apply]

@[simp] theorem getScalar_maskTensor {n : ℕ} (m : Fin n → Bool) (j : Fin n) :
    (maskTensor m).getScalar j = m j := by
  simp [maskTensor, getScalar_eq_apply]

/-- Attention weight on token `j : Fin n` for function-represented scores `s : Fin n → ℝ`
and boolean mask `m : Fin n → Bool`, directly wrapping `Objects.Architecture.Attention.rowWeights`. -/
def iclRowWeights {n : ℕ} (s : Fin n → ℝ) (m : Fin n → Bool) (j : Fin n) : ℝ :=
  (rowWeights (scoreTensor s) (maskTensor m)).getScalar j

/-- Attention row output in a normed space `E` for function-represented scores `s : Fin n → ℝ`
and boolean mask `m : Fin n → Bool`, directly wrapping `Objects.Architecture.Attention.rowOutput`. -/
def iclRowOutput {n : ℕ} (s : Fin n → ℝ) (m : Fin n → Bool) (values : Fin n → E) : E :=
  rowOutput (scoreTensor s) (maskTensor m) values

/-! ## 1. Score Update Dynamics & Linear Logit-Margin Growth -/

/-- Single gradient / alignment step on an attention score vector `scores : Fin n → ℝ`
with learning rate `η` along a score-gradient direction `g_score : Fin n → ℝ`. -/
def scoreStep {n : ℕ} (η : ℝ) (scores g_score : Fin n → ℝ) : Fin n → ℝ :=
  fun j => scores j + η * g_score j

/-- `T`-step score trajectory starting from `scores₀ : Fin n → ℝ` driven by a sequence of
score-gradient directions `g_seq : ℕ → Fin n → ℝ` with learning rate `η`. -/
def scoreTrajectory {n : ℕ} (η : ℝ) (scores₀ : Fin n → ℝ) (g_seq : ℕ → Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => scores₀
  | t + 1 => scoreStep η (scoreTrajectory η scores₀ g_seq t) (g_seq t)

@[simp] theorem scoreTrajectory_zero {n : ℕ} (η : ℝ) (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ) :
    scoreTrajectory η scores₀ g_seq 0 = scores₀ :=
  rfl

@[simp] theorem scoreTrajectory_succ {n : ℕ} (η : ℝ) (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ) (t : ℕ) :
    scoreTrajectory η scores₀ g_seq (t + 1) =
      scoreStep η (scoreTrajectory η scores₀ g_seq t) (g_seq t) :=
  rfl

/-- Single-step logit-margin growth: if `scores` has logit margin `γ` at target key `i_star`
over all other unmasked keys `j ≠ i_star`, and `g_score` separates `i_star` from all other unmasked
keys by at least `Δ_g`, then for `η ≥ 0`, `scoreStep η scores g_score` has logit margin
`γ + η * Δ_g` at `i_star`. -/
theorem logitMargin_after_step {n : ℕ}
    (η γ Δ_g : ℝ)
    (scores g_score : Fin n → ℝ)
    (mask : Fin n → Bool)
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hmargin : ∀ j : Fin n, mask j = true → j ≠ i_star → scores j ≤ scores i_star - γ)
    (hsep : ∀ j : Fin n, mask j = true → j ≠ i_star → g_score j ≤ g_score i_star - Δ_g) :
    ∀ j : Fin n, mask j = true → j ≠ i_star →
      scoreStep η scores g_score j ≤ scoreStep η scores g_score i_star - (γ + η * Δ_g) := by
  intro j hmj hj_ne
  unfold scoreStep
  have hs := hmargin j hmj hj_ne
  have hg := hsep j hmj hj_ne
  have hηg : η * g_score j ≤ η * (g_score i_star - Δ_g) :=
    mul_le_mul_of_nonneg_left hg hη
  linarith

/-- Multi-step linear logit-margin growth by induction on `T : ℕ`. -/
theorem logitMargin_trajectory_ge {n : ℕ}
    (η γ₀ Δ_g : ℝ)
    (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ)
    (mask : Fin n → Bool)
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hmargin₀ : ∀ j : Fin n, mask j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), mask j = true → j ≠ i_star →
      g_seq t j ≤ g_seq t i_star - Δ_g)
    (T : ℕ) :
    ∀ j : Fin n, mask j = true → j ≠ i_star →
      scoreTrajectory η scores₀ g_seq T j ≤
        scoreTrajectory η scores₀ g_seq T i_star - (γ₀ + (T : ℝ) * η * Δ_g) := by
  induction T with
  | zero =>
      intro j hmj hj_ne
      simp only [scoreTrajectory_zero, Nat.cast_zero, zero_mul, add_zero]
      exact hmargin₀ j hmj hj_ne
  | succ t ih =>
      intro j hmj hj_ne
      have hstep := logitMargin_after_step η (γ₀ + (t : ℝ) * η * Δ_g) Δ_g
        (scoreTrajectory η scores₀ g_seq t) (g_seq t) mask i_star hη ih (hsep t) j hmj hj_ne
      simp only [scoreTrajectory_succ, Nat.cast_add, Nat.cast_one]
      linarith

/-- Tensor-indexed version of `logitMargin_trajectory_ge` directly producing
`AttentionLogitStability.HasLogitMargin`. -/
theorem hasLogitMargin_scoreTensor_trajectory {n : ℕ}
    (η γ₀ Δ_g : ℝ)
    (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ)
    (mask : Tensor Bool [n])
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hi_star : mask.getScalar i_star = true)
    (hmargin₀ : ∀ j : Fin n, mask.getScalar j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), mask.getScalar j = true → j ≠ i_star →
      g_seq t j ≤ g_seq t i_star - Δ_g)
    (T : ℕ) :
    HasLogitMargin (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask i_star
      (γ₀ + (T : ℝ) * η * Δ_g) := by
  refine ⟨hi_star, fun j hj_ne hmj => ?_⟩
  simp only [getScalar_scoreTensor]
  have h := logitMargin_trajectory_ge η γ₀ Δ_g scores₀ g_seq
    (fun k => mask.getScalar k) i_star hη hmargin₀ hsep T j hmj hj_ne
  linarith

/-! ## 2. Bilinear Query-Key Gradient Step Separation -/

/-- Scaled dot-product bilinear score between a query vector `q : Fin d_k → ℝ` and a key
matrix `K : Fin n → Fin d_k → ℝ` with scaling factor `scale : ℝ` (typically `1 / √d_k`). -/
def bilinearScore {n d_k : ℕ} (scale : ℝ) (q : Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) :
    Fin n → ℝ :=
  fun j => scale * ∑ l : Fin d_k, q l * K j l

/-- Bilinear decomposition of query updates: updating `q ↦ q + η • d_q` induces an exact score
step `scoreStep η (bilinearScore scale q K) (bilinearScore scale d_q K)`. -/
theorem bilinearScore_step_eq {n d_k : ℕ}
    (cScale η : ℝ) (qVec d_q : Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) :
    bilinearScore cScale (fun l => qVec l + η * d_q l) K =
      scoreStep η (bilinearScore cScale qVec K) (bilinearScore cScale d_q K) := by
  funext j
  unfold bilinearScore scoreStep
  have hsum :
      (∑ l : Fin d_k, (qVec l + η * d_q l) * K j l) =
        (∑ l : Fin d_k, qVec l * K j l) + η * (∑ l : Fin d_k, d_q l * K j l) := by
    calc
      (∑ l : Fin d_k, (qVec l + η * d_q l) * K j l) =
          ∑ l : Fin d_k, (qVec l * K j l + η * (d_q l * K j l)) :=
        Finset.sum_congr rfl fun l _ => by ring
      _ = (∑ l : Fin d_k, qVec l * K j l) + ∑ l : Fin d_k, η * (d_q l * K j l) :=
        Finset.sum_add_distrib
      _ = (∑ l : Fin d_k, qVec l * K j l) + η * (∑ l : Fin d_k, d_q l * K j l) := by
        rw [← Finset.mul_sum]
  rw [hsum]
  ring

/-- `T`-step query trajectory `q_T = q₀ + (T * η) • d_q` along a fixed alignment direction `d_q`. -/
def bilinearQueryTrajectory {d_k : ℕ} (η : ℝ) (q₀ d_q : Fin d_k → ℝ) : ℕ → (Fin d_k → ℝ)
  | 0 => q₀
  | t + 1 => fun l => bilinearQueryTrajectory η q₀ d_q t l + η * d_q l

/-- The bilinear scores along `bilinearQueryTrajectory` coincide identically with
`scoreTrajectory`. -/
theorem bilinearScore_trajectory_eq {n d_k : ℕ}
    (cScale η : ℝ) (qInit d_q : Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (T : ℕ) :
    bilinearScore cScale (bilinearQueryTrajectory η qInit d_q T) K =
      scoreTrajectory η (bilinearScore cScale qInit K) (fun _ => bilinearScore cScale d_q K) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
      simp only [bilinearQueryTrajectory, scoreTrajectory_succ]
      rw [bilinearScore_step_eq, ih]

/-- **Bilinear Query-Key Gradient Step Separation**:
if the target key `K i_star` has correlation margin `Δ_K` over all other unmasked keys `j ≠ i_star`,
then for `scale ≥ 0`, `bilinearScore scale (K i_star) K` separates `i_star` from every other
unmasked key by at least `scale * Δ_K`. -/
theorem queryStep_score_separation {n d_k : ℕ}
    (scale Δ_K : ℝ)
    (K : Fin n → Fin d_k → ℝ)
    (mask : Fin n → Bool)
    (i_star : Fin n)
    (hscale : 0 ≤ scale)
    (hcorr : ∀ j : Fin n, mask j = true → j ≠ i_star →
      ∑ l : Fin d_k, K i_star l * (K i_star l - K j l) ≥ Δ_K) :
    ∀ j : Fin n, mask j = true → j ≠ i_star →
      bilinearScore scale (K i_star) K j ≤
        bilinearScore scale (K i_star) K i_star - scale * Δ_K := by
  intro j hmj hj_ne
  unfold bilinearScore
  have hdiff :
      scale * (∑ l : Fin d_k, K i_star l * K i_star l) -
        scale * (∑ l : Fin d_k, K i_star l * K j l) =
      scale * (∑ l : Fin d_k, K i_star l * (K i_star l - K j l)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  have hmul :
      scale * Δ_K ≤ scale * (∑ l : Fin d_k, K i_star l * (K i_star l - K j l)) :=
    mul_le_mul_of_nonneg_left (hcorr j hmj hj_ne) hscale
  linarith

/-- One-step bilinear query alignment margin growth: updating `q` to `q + η • K i_star` increases
the attention logit margin of `bilinearScore scale q K` at `i_star` from `γ` to
`γ + η * (scale * Δ_K)`. -/
theorem bilinearQueryStep_margin_growth {n d_k : ℕ}
    (scale η γ Δ_K : ℝ)
    (q : Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ)
    (mask : Fin n → Bool)
    (i_star : Fin n)
    (hscale : 0 ≤ scale)
    (hη : 0 ≤ η)
    (hmargin : ∀ j : Fin n, mask j = true → j ≠ i_star →
      bilinearScore scale q K j ≤ bilinearScore scale q K i_star - γ)
    (hcorr : ∀ j : Fin n, mask j = true → j ≠ i_star →
      ∑ l : Fin d_k, K i_star l * (K i_star l - K j l) ≥ Δ_K) :
    ∀ j : Fin n, mask j = true → j ≠ i_star →
      bilinearScore scale (fun l => q l + η * K i_star l) K j ≤
        bilinearScore scale (fun l => q l + η * K i_star l) K i_star - (γ + η * (scale * Δ_K)) := by
  rw [bilinearScore_step_eq]
  exact logitMargin_after_step η γ (scale * Δ_K)
    (bilinearScore scale q K) (bilinearScore scale (K i_star) K) mask i_star hη hmargin
    (queryStep_score_separation scale Δ_K K mask i_star hscale hcorr)

/-! ## 3. Exponential Convergence & Step Complexity of In-Context Retrieval -/

theorem exp_neg_trajectory_margin_eq (γ₀ η Δ_g : ℝ) (T : ℕ) :
    Real.exp (-(γ₀ + (T : ℝ) * η * Δ_g)) =
      Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g) := by
  have hneg : -(γ₀ + (T : ℝ) * η * Δ_g) = (-γ₀) + (-(T : ℝ) * η * Δ_g) := by ring
  rw [hneg, Real.exp_add]

/-- **Exponential Convergence of Target Attention Weight**:
along a `T`-step alignment trajectory, the complementary attention weight on all non-target tokens
decays exponentially as `((n - 1 : ℕ) : ℝ) * exp (-γ₀) * exp (-T * η * Δ_g)`. -/
theorem icl_attention_weight_convergence {n : ℕ}
    (η γ₀ Δ_g : ℝ)
    (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ)
    (mask : Tensor Bool [n])
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hi_star : mask.getScalar i_star = true)
    (hmargin₀ : ∀ j : Fin n, mask.getScalar j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), mask.getScalar j = true → j ≠ i_star →
      g_seq t j ≤ g_seq t i_star - Δ_g)
    (T : ℕ) :
    1 - (rowWeights (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask).getScalar i_star ≤
      ((n - 1 : ℕ) : ℝ) * Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g) := by
  have hmarginT := hasLogitMargin_scoreTensor_trajectory η γ₀ Δ_g scores₀ g_seq mask i_star
    hη hi_star hmargin₀ hsep T
  have hfocus := logit_margin_implies_focused
    (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask i_star
    (γ₀ + (T : ℝ) * η * Δ_g) hmarginT
  rw [exp_neg_trajectory_margin_eq, ← mul_assoc] at hfocus
  linarith

/-- Real-cast `((n : ℝ) - 1)` form of `icl_attention_weight_convergence`. -/
theorem icl_attention_weight_convergence_real_sub {n : ℕ}
    (η γ₀ Δ_g : ℝ)
    (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ)
    (mask : Tensor Bool [n])
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hi_star : mask.getScalar i_star = true)
    (hmargin₀ : ∀ j : Fin n, mask.getScalar j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), mask.getScalar j = true → j ≠ i_star →
      g_seq t j ≤ g_seq t i_star - Δ_g)
    (T : ℕ) :
    1 - (rowWeights (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask).getScalar i_star ≤
      ((n : ℝ) - 1) * Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g) := by
  have hn1 : 1 ≤ n := by have := i_star.isLt; omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [← hcast]
  exact icl_attention_weight_convergence η γ₀ Δ_g scores₀ g_seq mask i_star hη hi_star hmargin₀ hsep T

/-- **Exponential Convergence of In-Context Retrieval Error**:
in any normed space `E`, under unmasked value dispersion `D_V ≥ 0`, after `T` alignment steps,
`‖rowOutput (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask values - values i_star‖ ≤ ((n : ℝ) - 1) * D_V * exp (-γ₀) * exp (-T * η * Δ_g)`. -/
theorem icl_retrieval_error_exponential_decay {n : ℕ}
    (η γ₀ Δ_g D_V : ℝ)
    (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ)
    (mask : Tensor Bool [n])
    (values : Fin n → E)
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hi_star : mask.getScalar i_star = true)
    (hmargin₀ : ∀ j : Fin n, mask.getScalar j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), mask.getScalar j = true → j ≠ i_star →
      g_seq t j ≤ g_seq t i_star - Δ_g)
    (hD_nonneg : 0 ≤ D_V)
    (hD : ∀ j : Fin n, mask.getScalar j = true → ‖values j - values i_star‖ ≤ D_V)
    (T : ℕ) :
    ‖rowOutput (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask values -
      values i_star‖ ≤
      ((n : ℝ) - 1) * D_V * Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g) := by
  have hn1 : 1 ≤ n := by have := i_star.isLt; omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hmarginT := hasLogitMargin_scoreTensor_trajectory η γ₀ Δ_g scores₀ g_seq mask i_star
    hη hi_star hmargin₀ hsep T
  have hstab := logit_margin_retrieval_error
    (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask values i_star
    (γ₀ + (T : ℝ) * η * Δ_g) D_V hD_nonneg hmarginT hD
  rw [hcast, exp_neg_trajectory_margin_eq] at hstab
  calc
    ‖rowOutput (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask values -
        values i_star‖ ≤
        ((n : ℝ) - 1) * (Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g)) * D_V := hstab
    _ = ((n : ℝ) - 1) * D_V * Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g) := by ring

/-- **Explicit Step Complexity Certificate for `ε`-Accurate In-Context Retrieval**:
once `(T : ℝ) * η * Δ_g ≥ Real.log (((n : ℝ) - 1) * D_V / ε) - γ₀`, the attention head retrieves
`values i_star` within norm error `ε`. -/
theorem icl_step_complexity_certificate {n : ℕ}
    (η γ₀ Δ_g D_V ε : ℝ)
    (scores₀ : Fin n → ℝ)
    (g_seq : ℕ → Fin n → ℝ)
    (mask : Tensor Bool [n])
    (values : Fin n → E)
    (i_star : Fin n)
    (hη : 0 ≤ η)
    (hi_star : mask.getScalar i_star = true)
    (hmargin₀ : ∀ j : Fin n, mask.getScalar j = true → j ≠ i_star → scores₀ j ≤ scores₀ i_star - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), mask.getScalar j = true → j ≠ i_star →
      g_seq t j ≤ g_seq t i_star - Δ_g)
    (hn : 0 < (n : ℝ) - 1)
    (hD_pos : 0 < D_V)
    (hε_pos : 0 < ε)
    (hD : ∀ j : Fin n, mask.getScalar j = true → ‖values j - values i_star‖ ≤ D_V)
    (T : ℕ)
    (hT : (T : ℝ) * η * Δ_g ≥ Real.log (((n : ℝ) - 1) * D_V / ε) - γ₀) :
    ‖rowOutput (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask values -
      values i_star‖ ≤ ε := by
  have hdecay := icl_retrieval_error_exponential_decay η γ₀ Δ_g D_V scores₀ g_seq mask values i_star
    hη hi_star hmargin₀ hsep hD_pos.le hD T
  have hC_pos : 0 < ((n : ℝ) - 1) * D_V := mul_pos hn hD_pos
  have hratio_pos : 0 < ((n : ℝ) - 1) * D_V / ε := div_pos hC_pos hε_pos
  have hlog_le : -(γ₀ + (T : ℝ) * η * Δ_g) ≤ -Real.log (((n : ℝ) - 1) * D_V / ε) := by
    linarith
  have hexp_le :
      Real.exp (-(γ₀ + (T : ℝ) * η * Δ_g)) ≤
        Real.exp (-Real.log (((n : ℝ) - 1) * D_V / ε)) :=
    Real.exp_le_exp.mpr hlog_le
  have hexp_inv :
      Real.exp (-Real.log (((n : ℝ) - 1) * D_V / ε)) =
        ε / (((n : ℝ) - 1) * D_V) := by
    rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  rw [exp_neg_trajectory_margin_eq, hexp_inv] at hexp_le
  calc
    ‖rowOutput (scoreTensor (scoreTrajectory η scores₀ g_seq T)) mask values -
        values i_star‖ ≤
        ((n : ℝ) - 1) * D_V * (Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g)) := by
      linarith
    _ ≤ ((n : ℝ) - 1) * D_V * (ε / (((n : ℝ) - 1) * D_V)) :=
      mul_le_mul_of_nonneg_left hexp_le hC_pos.le
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)

/-! ## 4. Population Risk on `Population` & Canonical `World.FewShotQKV` / `Objects.Setup` -/

/-- Pointwise squared-error comparison between the `T`-step trained in-context attention head
and the ideal oracle retriever `values z (i_star z)`. -/
theorem icl_pointwise_sq_error_le_oracle {Z : Type*} {n : ℕ}
    (η γ₀ Δ_g D_V : ℝ)
    (scores₀ : Z → Fin n → ℝ)
    (g_seq : Z → ℕ → Fin n → ℝ)
    (mask : Z → Tensor Bool [n])
    (values : Z → Fin n → E)
    (i_star : Z → Fin n)
    (label : Z → E)
    (z : Z)
    (hη : 0 ≤ η)
    (hi_star : (mask z).getScalar (i_star z) = true)
    (hmargin₀ : ∀ j : Fin n, (mask z).getScalar j = true → j ≠ i_star z →
      scores₀ z j ≤ scores₀ z (i_star z) - γ₀)
    (hsep : ∀ (t : ℕ) (j : Fin n), (mask z).getScalar j = true → j ≠ i_star z →
      g_seq z t j ≤ g_seq z t (i_star z) - Δ_g)
    (hD_nonneg : 0 ≤ D_V)
    (hD : ∀ j : Fin n, (mask z).getScalar j = true →
      ‖values z j - values z (i_star z)‖ ≤ D_V)
    (T : ℕ) :
    ‖rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
        (mask z) (values z) - label z‖ ^ 2 ≤
      2 * ‖values z (i_star z) - label z‖ ^ 2 +
        2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g)) ^ 2 := by
  have hn1 : 1 ≤ n := by have := (i_star z).isLt; omega
  have hn_nonneg : 0 ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hδ_nonneg : 0 ≤ ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g) :=
    mul_nonneg (mul_nonneg hn_nonneg hD_nonneg) (Real.exp_pos _).le
  have hdecay := icl_retrieval_error_exponential_decay η γ₀ Δ_g D_V
    (scores₀ z) (g_seq z) (mask z) (values z) (i_star z)
    hη hi_star hmargin₀ hsep hD_nonneg hD T
  have hexp_eq :
      ((n : ℝ) - 1) * D_V * Real.exp (-γ₀) * Real.exp (-(T : ℝ) * η * Δ_g) =
        ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g) := by
    have h1 : -γ₀ - (T : ℝ) * η * Δ_g = (-γ₀) + (-(T : ℝ) * η * Δ_g) := by ring
    rw [h1, Real.exp_add, mul_assoc]
  rw [hexp_eq] at hdecay
  exact sq_norm_le_double
    (rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
      (mask z) (values z))
    (values z (i_star z))
    (label z)
    hδ_nonneg
    hdecay

/-- **Population Risk of In-Context Retrieval** (via `Foundations.Probability.MomentEnvelopes`):
for any `P : Population Z`, after `T` steps of in-context alignment (`η ≥ 0`), the attention head
has integrable squared-error loss and population MSE bounded by
`2 * P.risk (oracle) + 2 * (((n : ℝ) - 1) * D_V * exp (-γ₀ - T * η * Δ_g)) ^ 2`. -/
theorem icl_population_risk_bound {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : Population Z)
    (η γ₀ Δ_g D_V : ℝ)
    (scores₀ : Z → Fin n → ℝ)
    (g_seq : Z → ℕ → Fin n → ℝ)
    (mask : Z → Tensor Bool [n])
    (values : Z → Fin n → E)
    (i_star : Z → Fin n)
    (label : Z → E)
    (T : ℕ)
    (hη : 0 ≤ η)
    (hD_nonneg : 0 ≤ D_V)
    (hmeas_icl : AEStronglyMeasurable
      (fun z =>
        ‖rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2)
      P.law)
    (hint_oracle : P.IntegrableLoss
      (fun z => ‖values z (i_star z) - label z‖ ^ 2))
    (hae : ∀ᵐ z ∂P.law,
      (mask z).getScalar (i_star z) = true ∧
      (∀ j : Fin n, (mask z).getScalar j = true → j ≠ i_star z →
        scores₀ z j ≤ scores₀ z (i_star z) - γ₀) ∧
      (∀ (t : ℕ) (j : Fin n), (mask z).getScalar j = true → j ≠ i_star z →
        g_seq z t j ≤ g_seq z t (i_star z) - Δ_g) ∧
      (∀ j : Fin n, (mask z).getScalar j = true →
        ‖values z j - values z (i_star z)‖ ≤ D_V)) :
    P.IntegrableLoss
      (fun z =>
        ‖rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2) ∧
    P.risk
      (fun z =>
        ‖rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
          (mask z) (values z) - label z‖ ^ 2) ≤
      2 * P.risk (fun z => ‖values z (i_star z) - label z‖ ^ 2) +
        2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g)) ^ 2 := by
  let δ := ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * Δ_g)
  let lossOracle : Z → ℝ := fun z => ‖values z (i_star z) - label z‖ ^ 2
  let lossICL : Z → ℝ := fun z =>
    ‖rowOutput (scoreTensor (scoreTrajectory η (scores₀ z) (g_seq z) T))
      (mask z) (values z) - label z‖ ^ 2
  let envelope : Z → ℝ := fun z => 2 * lossOracle z + 2 * δ ^ 2
  have hconst : Integrable (fun _ : Z => 2 * δ ^ 2) P.law := integrable_const _
  have henv_int : Integrable envelope P.law := (hint_oracle.const_mul 2).add hconst
  have hae_bound : ∀ᵐ z ∂P.law, 0 ≤ lossICL z ∧ lossICL z ≤ envelope z :=
    hae.mono fun z hz =>
      ⟨sq_nonneg _,
        icl_pointwise_sq_error_le_oracle η γ₀ Δ_g D_V scores₀ g_seq mask values i_star label z
          hη hz.1 hz.2.1 hz.2.2.1 hD_nonneg hz.2.2.2 T⟩
  obtain ⟨hi_icl, hle⟩ := risk_le_envelope P lossICL envelope hmeas_icl henv_int hae_bound
  refine ⟨hi_icl, ?_⟩
  unfold Population.risk at hle ⊢
  rw [integral_add (hint_oracle.const_mul 2) hconst, integral_const_mul, integral_const] at hle
  have hprob : P.law.real Set.univ = 1 := by simp
  rw [hprob, one_smul] at hle
  exact hle

/-- Prompt carrier type of a continuous `Objects.Protocol.World.FewShotQKV` world. -/
abbrev FewShotPrompt (E : Type*) (d_k n : ℕ) :=
  (Fin n → Fin d_k → ℝ) × (Fin n → E) × (Fin n → Bool) × (Fin d_k → ℝ)

/-- Attention-head predictor after `T` bilinear query-alignment steps on a `FewShotPrompt`. -/
def fewShotBilinearModel {d_k n : ℕ}
    (scale η : ℝ)
    (i_star : FewShotPrompt E d_k n → Fin n)
    (T : ℕ) (p : FewShotPrompt E d_k n) : E :=
  iclRowOutput
    (bilinearScore scale (bilinearQueryTrajectory η p.2.2.2 (p.1 (i_star p)) T) p.1)
    p.2.2.1 p.2.1

/-- **Canonical `Objects.Protocol.World.FewShotQKV` & `Objects.Setup` `ennRisk` Bound**:
for ANY continuous few-shot QKV world `w : World.FewShotQKV (Fin d_k → ℝ) E (Fin d_k → ℝ) E n`,
ANY `Objects.Setup` running `fewShotBilinearModel scale η i_star T` on `w.toWorld` with squared-norm
loss `‖o - y‖²`, if almost surely under `w.toWorld.dataLaw` the target token `i_star p` is unmasked,
initial bilinear scores have margin `γ₀`, keys have correlation margin `Δ_K`, and unmasked values
have dispersion at most `D_V`, then the `ℝ≥0∞`-valued population risk satisfies
`ennRisk s θ ≤ 2 * ∫⁻ z, ofReal ‖z.1.2.1 (i_star z.1) - z.2‖² ∂(dataLaw s) + ofReal (2 * (((n : ℝ) - 1) * D_V * exp (-γ₀ - T * η * (scale * Δ_K))) ^ 2)`. -/
theorem fewShotQKV_setup_ennRisk_bound
    [MeasurableSpace E] {Θ U Tm D : Type*} [Zero Tm]
    [MeasurableSpace U] [MeasurableSpace D] {d_k n : ℕ}
    (w : World.FewShotQKV (Fin d_k → ℝ) E (Fin d_k → ℝ) E n)
    [IsProbabilityMeasure w.promptLaw] [IsMarkovKernel w.targetKernel]
    (s : Setup (FewShotPrompt E d_k n) E E Θ U Tm D)
    (hworld : s.world = w.toWorld)
    (hloss : ∀ o y, s.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal))
    (scale η γ₀ Δ_K D_V : ℝ)
    (i_star : FewShotPrompt E d_k n → Fin n)
    (T : ℕ) (θ : Θ)
    (hmodel : s.model θ = fewShotBilinearModel scale η i_star T)
    (hscale : 0 ≤ scale) (hη : 0 ≤ η) (hD_nonneg : 0 ≤ D_V)
    (hmeas_oracle : AEMeasurable
      (fun z : FewShotPrompt E d_k n × E =>
        ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2)) (dataLaw s))
    (hae : ∀ᵐ z ∂(dataLaw s),
      z.1.2.2.1 (i_star z.1) = true ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ i_star z.1 →
        bilinearScore scale z.1.2.2.2 z.1.1 j ≤
          bilinearScore scale z.1.2.2.2 z.1.1 (i_star z.1) - γ₀) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ i_star z.1 →
        ∑ l : Fin d_k, z.1.1 (i_star z.1) l * (z.1.1 (i_star z.1) l - z.1.1 j l) ≥ Δ_K) ∧
      (∀ j : Fin n, z.1.2.2.1 j = true →
        ‖z.1.2.1 j - z.1.2.1 (i_star z.1)‖ ≤ D_V)) :
    ennRisk s θ ≤
      2 * (∫⁻ z : FewShotPrompt E d_k n × E,
            ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) ∂(dataLaw s)) +
        ENNReal.ofReal
          (2 * (((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * (scale * Δ_K))) ^ 2) := by
  have hprob : IsProbabilityMeasure (dataLaw s) := by
    unfold dataLaw
    rw [hworld]
    unfold World.FewShotQKV.toWorld World.dataLaw
    infer_instance
  let δ := ((n : ℝ) - 1) * D_V * Real.exp (-γ₀ - (T : ℝ) * η * (scale * Δ_K))
  have hae_pt : ∀ᵐ z ∂(dataLaw s),
      pointLossENN s θ z ≤
        2 * ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) +
          ENNReal.ofReal (2 * δ ^ 2) := by
    filter_upwards [hae] with z hz
    rcases hz with ⟨histar, hm0, hcorr, hdisp⟩
    have hsep : ∀ (_t : ℕ) (j : Fin n),
        (maskTensor z.1.2.2.1).getScalar j = true → j ≠ i_star z.1 →
          bilinearScore scale (z.1.1 (i_star z.1)) z.1.1 j ≤
            bilinearScore scale (z.1.1 (i_star z.1)) z.1.1 (i_star z.1) - scale * Δ_K := by
      intro _ j hmj hjne
      rw [getScalar_maskTensor] at hmj
      exact queryStep_score_separation scale Δ_K z.1.1 z.1.2.2.1 (i_star z.1) hscale hcorr j hmj hjne
    have hsq := icl_pointwise_sq_error_le_oracle (Z := FewShotPrompt E d_k n × E)
      η γ₀ (scale * Δ_K) D_V
      (fun w' => bilinearScore scale w'.1.2.2.2 w'.1.1)
      (fun w' _ => bilinearScore scale (w'.1.1 (i_star w'.1)) w'.1.1)
      (fun w' => maskTensor w'.1.2.2.1)
      (fun w' => w'.1.2.1)
      (fun w' => i_star w'.1)
      (fun w' => w'.2)
      z hη
      (by simpa [getScalar_maskTensor] using histar)
      (fun j hmj hjne => hm0 j (by simpa [getScalar_maskTensor] using hmj) hjne)
      hsep hD_nonneg
      (fun j hmj => hdisp j (by simpa [getScalar_maskTensor] using hmj))
      T
    have heval : s.model θ z.1 =
        rowOutput
          (scoreTensor (scoreTrajectory η (bilinearScore scale z.1.2.2.2 z.1.1)
            (fun _ => bilinearScore scale (z.1.1 (i_star z.1)) z.1.1) T))
          (maskTensor z.1.2.2.1) z.1.2.1 := by
      rw [hmodel]
      unfold fewShotBilinearModel iclRowOutput
      rw [bilinearScore_trajectory_eq]
    have hptENN : pointLossENN s θ z = ENNReal.ofReal (‖s.model θ z.1 - z.2‖ ^ 2) := by
      unfold pointLossENN pointLoss
      rw [hloss, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [hptENN, heval]
    calc ENNReal.ofReal
          (‖rowOutput
              (scoreTensor (scoreTrajectory η (bilinearScore scale z.1.2.2.2 z.1.1)
                (fun _ => bilinearScore scale (z.1.1 (i_star z.1)) z.1.1) T))
              (maskTensor z.1.2.2.1) z.1.2.1 - z.2‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2 + 2 * δ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (2 * ‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) + ENNReal.ofReal (2 * δ ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ = 2 * ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) + ENNReal.ofReal (2 * δ ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc ennRisk s θ
      = ∫⁻ z, pointLossENN s θ z ∂(dataLaw s) := rfl
    _ ≤ ∫⁻ z, (2 * ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) +
          ENNReal.ofReal (2 * δ ^ 2)) ∂(dataLaw s) := lintegral_mono_ae hae_pt
    _ = (∫⁻ z, 2 * ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) ∂(dataLaw s)) +
          ∫⁻ _, ENNReal.ofReal (2 * δ ^ 2) ∂(dataLaw s) :=
        lintegral_add_left' (hmeas_oracle.const_mul 2) _
    _ = 2 * (∫⁻ z, ENNReal.ofReal (‖z.1.2.1 (i_star z.1) - z.2‖ ^ 2) ∂(dataLaw s)) +
          ENNReal.ofReal (2 * δ ^ 2) := by
        rw [lintegral_const_mul' 2 _ (by simp), lintegral_const, measure_univ, mul_one]

/-! ## 5. First-Class `Problems.TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

/-- Shared carrier for single-step score-margin growth vs. bilinear query-key alignment step. -/
structure ScoreStepCarrier (n d_k : ℕ) where
  scale : ℝ
  η : ℝ
  γ : ℝ
  Δ_K : ℝ
  q : Fin d_k → ℝ
  K : Fin n → Fin d_k → ℝ
  scores : Fin n → ℝ
  g_score : Fin n → ℝ
  mask : Fin n → Bool
  i_star : Fin n

/-- First-class `TheoremFamily` for general single-step score logit-margin growth. -/
def scoreMarginStep_theoremFamily (n d_k : ℕ) :
    TheoremFamily (ScoreStepCarrier n d_k) where
  region := {c | 0 ≤ c.η ∧
      (∀ j, c.mask j = true → j ≠ c.i_star → c.scores j ≤ c.scores c.i_star - c.γ) ∧
      (∀ j, c.mask j = true → j ≠ c.i_star → c.g_score j ≤ c.g_score c.i_star - c.scale * c.Δ_K)}
  conclusion := fun c =>
    ∀ j, c.mask j = true → j ≠ c.i_star →
      scoreStep c.η c.scores c.g_score j ≤
        scoreStep c.η c.scores c.g_score c.i_star - (c.γ + c.η * (c.scale * c.Δ_K))
  family := .optimization
  signature :=
    { observable := .optimization
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    logitMargin_after_step c.η c.γ (c.scale * c.Δ_K) c.scores c.g_score c.mask c.i_star
      hc.1 hc.2.1 hc.2.2

/-- First-class `TheoremFamily` for bilinear query-key step margin growth. -/
def bilinearQueryStep_theoremFamily (n d_k : ℕ) :
    TheoremFamily (ScoreStepCarrier n d_k) where
  region := {c | 0 ≤ c.scale ∧ 0 ≤ c.η ∧
      c.scores = bilinearScore c.scale c.q c.K ∧
      c.g_score = bilinearScore c.scale (c.K c.i_star) c.K ∧
      (∀ j, c.mask j = true → j ≠ c.i_star →
        bilinearScore c.scale c.q c.K j ≤ bilinearScore c.scale c.q c.K c.i_star - c.γ) ∧
      (∀ j, c.mask j = true → j ≠ c.i_star →
        ∑ l : Fin d_k, c.K c.i_star l * (c.K c.i_star l - c.K j l) ≥ c.Δ_K)}
  conclusion := fun c =>
    ∀ j, c.mask j = true → j ≠ c.i_star →
      bilinearScore c.scale (fun l => c.q l + c.η * c.K c.i_star l) c.K j ≤
        bilinearScore c.scale (fun l => c.q l + c.η * c.K c.i_star l) c.K c.i_star -
          (c.γ + c.η * (c.scale * c.Δ_K))
  family := .optimization
  signature :=
    { observable := .optimization
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    bilinearQueryStep_margin_growth c.scale c.η c.γ c.Δ_K c.q c.K c.mask c.i_star
      hc.1 hc.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2

/-- **Kernel-Checked Dominance**: general score-margin growth dominates bilinear query-key step
margin growth. -/
theorem scoreMarginStep_dominates_bilinearQueryStep (n d_k : ℕ) :
    Dominates
      (scoreMarginStep_theoremFamily n d_k).toClaimSpec
      (bilinearQueryStep_theoremFamily n d_k).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hc with ⟨hscale, hη, hsc, hg, hm, hcorr⟩
    refine ⟨hη, ?_, ?_⟩
    · rw [hsc]; exact hm
    · rw [hg]; exact queryStep_score_separation c.scale c.Δ_K c.K c.mask c.i_star hscale hcorr
  · intro c hc hgen
    rcases hc with ⟨_, _, hsc, hg, _, _⟩
    dsimp only [scoreMarginStep_theoremFamily, bilinearQueryStep_theoremFamily] at hgen ⊢
    rw [bilinearScore_step_eq, ← hsc, ← hg]
    exact hgen

/-- Carrier for multi-step exponential in-context retrieval decay. -/
structure ICLRetrievalCarrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  η : ℝ
  γ₀ : ℝ
  Δ_g : ℝ
  D_V : ℝ
  scores₀ : Fin n → ℝ
  g_seq : ℕ → Fin n → ℝ
  mask : Tensor Bool [n]
  values : Fin n → E
  i_star : Fin n
  T : ℕ

/-- First-class `TheoremFamily` for exponential in-context retrieval error decay. -/
def iclRetrievalDecay_theoremFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    TheoremFamily (ICLRetrievalCarrier E n) where
  region := {c | 0 ≤ c.η ∧ c.mask.getScalar c.i_star = true ∧
      (∀ j, c.mask.getScalar j = true → j ≠ c.i_star → c.scores₀ j ≤ c.scores₀ c.i_star - c.γ₀) ∧
      (∀ t j, c.mask.getScalar j = true → j ≠ c.i_star → c.g_seq t j ≤ c.g_seq t c.i_star - c.Δ_g) ∧
      0 ≤ c.D_V ∧
      (∀ j, c.mask.getScalar j = true → ‖c.values j - c.values c.i_star‖ ≤ c.D_V)}
  conclusion := fun c =>
    ‖rowOutput (scoreTensor (scoreTrajectory c.η c.scores₀ c.g_seq c.T)) c.mask c.values -
      c.values c.i_star‖ ≤
      ((n : ℝ) - 1) * c.D_V * Real.exp (-c.γ₀) * Real.exp (-(c.T : ℝ) * c.η * c.Δ_g)
  family := .optimization
  signature :=
    { observable := .optimization
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := fun c hc =>
    icl_retrieval_error_exponential_decay c.η c.γ₀ c.Δ_g c.D_V c.scores₀ c.g_seq c.mask
      c.values c.i_star hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 c.T

/-- Carrier for `World.FewShotQKV` / `Objects.Setup` population `ennRisk` bound. -/
structure FewShotQKVSetupCarrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {Θ U Tm D : Type*} [Zero Tm] [MeasurableSpace U] [MeasurableSpace D]
    (d_k n : ℕ) where
  world : World.FewShotQKV (Fin d_k → ℝ) E (Fin d_k → ℝ) E n
  setup : Setup (FewShotPrompt E d_k n) E E Θ U Tm D
  scale : ℝ
  η : ℝ
  γ₀ : ℝ
  Δ_K : ℝ
  D_V : ℝ
  i_star : FewShotPrompt E d_k n → Fin n
  T : ℕ
  θ : Θ

/-- First-class `TheoremFamily` for `World.FewShotQKV` bilinear ICL `ennRisk` convergence. -/
def fewShotQKVEnnRisk_theoremFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {Θ U Tm D : Type*} [Zero Tm] [MeasurableSpace U] [MeasurableSpace D]
    (d_k n : ℕ) :
    TheoremFamily (FewShotQKVSetupCarrier E (Θ := Θ) (U := U) (Tm := Tm) (D := D) d_k n) where
  region := {c | IsProbabilityMeasure c.world.promptLaw ∧ IsMarkovKernel c.world.targetKernel ∧
      c.setup.world = c.world.toWorld ∧
      (∀ o y, c.setup.loss o y = ((‖o - y‖ ^ 2 : ℝ) : EReal)) ∧
      c.setup.model c.θ = fewShotBilinearModel c.scale c.η c.i_star c.T ∧
      0 ≤ c.scale ∧ 0 ≤ c.η ∧ 0 ≤ c.D_V ∧
      AEMeasurable (fun z : FewShotPrompt E d_k n × E =>
        ENNReal.ofReal (‖z.1.2.1 (c.i_star z.1) - z.2‖ ^ 2)) (dataLaw c.setup) ∧
      (∀ᵐ z ∂(dataLaw c.setup),
        z.1.2.2.1 (c.i_star z.1) = true ∧
        (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ c.i_star z.1 →
          bilinearScore c.scale z.1.2.2.2 z.1.1 j ≤
            bilinearScore c.scale z.1.2.2.2 z.1.1 (c.i_star z.1) - c.γ₀) ∧
        (∀ j : Fin n, z.1.2.2.1 j = true → j ≠ c.i_star z.1 →
          ∑ l : Fin d_k, z.1.1 (c.i_star z.1) l * (z.1.1 (c.i_star z.1) l - z.1.1 j l) ≥ c.Δ_K) ∧
        (∀ j : Fin n, z.1.2.2.1 j = true →
          ‖z.1.2.1 j - z.1.2.1 (c.i_star z.1)‖ ≤ c.D_V))}
  conclusion := fun c =>
    ennRisk c.setup c.θ ≤
      2 * (∫⁻ z : FewShotPrompt E d_k n × E,
            ENNReal.ofReal (‖z.1.2.1 (c.i_star z.1) - z.2‖ ^ 2) ∂(dataLaw c.setup)) +
        ENNReal.ofReal
          (2 * (((n : ℝ) - 1) * c.D_V *
            Real.exp (-c.γ₀ - (c.T : ℝ) * c.η * (c.scale * c.Δ_K))) ^ 2)
  family := .optimization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := fun c hc => by
    rcases hc with ⟨hprob, hmarkov, hworld, hloss, hmodel, hscale, hη, hD, hmeas, hae⟩
    have := hprob
    have := hmarkov
    exact fewShotQKV_setup_ennRisk_bound c.world c.setup hworld hloss
      c.scale c.η c.γ₀ c.Δ_K c.D_V c.i_star c.T c.θ hmodel hscale hη hD hmeas hae

end OpenTheory.Theorems.Optimization.InContextRetrieval
