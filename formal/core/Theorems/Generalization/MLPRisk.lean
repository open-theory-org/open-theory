import Theorems.Landscape.MLPBatchBounds
import Theorems.Generalization.PredictionGap
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Single-Observation Closed Statistical Risk for Nonlinear Two-Layer MLPs (`Theorems/Generalization/MLPRisk.lean`)

Layer 5 (`Theorems.Generalization.MLPRisk`) proves the closed single-observation expected squared
error guarantee for actual `T`-step nonlinear first-layer GD on `SmoothTwoLayerMLP` (with frozen
readout, initialization-centered `W₁` regularization, and bounded mean-zero finitely supported
label noise), discharging all residual and trajectory-gap hypotheses from initialization alone and
exporting a first-class `Problems.TheoremFamily` record.
-/

noncomputable section

open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open OpenTheory.Theorems.Landscape.MLPBatchBounds
open OpenTheory.Theorems.Generalization.PredictionGap
open scoped BigOperators

namespace OpenTheory.Theorems.Generalization.MLPRisk

variable {d m : ℕ}

/-! ## 1. Single-Example Nonlinear vs Linearized Trajectory & Residual Envelope -/

/-- Single-example output residual `net.forward x - y`. -/
def outputResidual (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y : ℝ) : ℝ :=
  net.forward x - y

/-- Single-example initialization-centered regularized GD step on `W₁`. -/
def regularizedStep (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => (1 - η * lam) * U i j -
    η * outputResidual (atDisplacement net U) x y * net.W₂ 0 i *
      deriv net.σ (preactivation (atDisplacement net U) x i) * x j

/-- `T`-step single-example nonlinear displacement trajectory from `U₀ = 0`. -/
def trajectory (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ) :
    ℕ → Matrix (Fin m) (Fin d) ℝ :=
  fun t => (regularizedStep net x y η lam)^[t] 0

/-- Cross-kernel between initial and displaced Jacobian rows at input `x`. -/
def crossKernel (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∑ i, net.W₂ 0 i ^ 2 * deriv net.σ (preactivation net x i) *
    deriv net.σ (preactivation (atDisplacement net U) x i) * inputEnergy x

/-- Scalar prediction recurrence of independently trained initial-Jacobian GD. -/
def predictionStep (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam z : ℝ) : ℝ :=
  z - η * ((z - y) * scalarKernel net x + lam * (z - net.forward x))

/-- `T`-step linearized scalar prediction trajectory starting at `net.forward x`. -/
def linearPrediction (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ)
    (T : ℕ) : ℝ :=
  (predictionStep net x y η lam)^[T] (net.forward x)

/-- Single-step geometric growth factor for the conservative finite-horizon residual envelope. -/
def growth (m : ℕ) (η A L E : ℝ) : ℝ :=
  1 + (η * A * L * E) * (1 + m * A * L)

/-- Conservative finite-horizon residual envelope after `T` steps. -/
def envelope (m : ℕ) (η A L E S : ℝ) (T : ℕ) : ℝ :=
  (1 + m * A * L) * S * growth m η A L E ^ T

/-- Closed deterministic nonlinear-to-ridge gap formula after `T` steps. -/
def gap (T m : ℕ) (η A L R M E K q S : ℝ) : ℝ :=
  let D : ℝ := T * (η * R * A * L * E)
  let B := M * m * A * D ^ 2
  let G := m * A ^ 2 * L * M * D * E
  B + T * η * (B * |K| + R * G) + q ^ T * S

private theorem preShift_step (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    preShift (regularizedStep net x y η lam U) x i =
      (1 - η * lam) * preShift U x i -
        η * outputResidual (atDisplacement net U) x y * net.W₂ 0 i *
          deriv net.σ (preactivation (atDisplacement net U) x i) * inputEnergy x := by
  unfold preShift regularizedStep inputEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem iterate_preShift_le (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ)
    {A L R : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hdecay : |1 - η * lam| ≤ 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (T : ℕ)
    (hres : ∀ t < T, |outputResidual (atDisplacement net (trajectory net x y η lam t)) x y| ≤ R)
    (i : Fin m) :
    |preShift (trajectory net x y η lam T) x i| ≤
      T * (η * R * A * L * inputEnergy x) := by
  induction T with
  | zero => simp [trajectory, preShift]
  | succ T ih =>
    have hi := ih (fun t ht => hres t (Nat.lt_succ_of_lt ht))
    have hr := hres T (Nat.lt_succ_self T)
    have hc : |η * outputResidual (atDisplacement net (trajectory net x y η lam T)) x y *
        net.W₂ 0 i * deriv net.σ
          (preactivation (atDisplacement net (trajectory net x y η lam T)) x i) *
        inputEnergy x| ≤ η * R * A * L * inputEnergy x := by
      simp only [abs_mul, abs_of_nonneg hη, abs_of_nonneg (inputEnergy_nonneg x)]
      gcongr
      · exact inputEnergy_nonneg x
      · exact hW i
      · exact hσ _
    have ht : trajectory net x y η lam (T + 1) =
        regularizedStep net x y η lam (trajectory net x y η lam T) := by
      simp only [trajectory, Function.iterate_succ_apply']
    rw [ht, preShift_step]
    calc
      _ ≤ |(1 - η * lam) * preShift (trajectory net x y η lam T) x i| +
          |η * outputResidual (atDisplacement net (trajectory net x y η lam T)) x y *
            net.W₂ 0 i * deriv net.σ
              (preactivation (atDisplacement net (trajectory net x y η lam T)) x i) *
            inputEnergy x| := abs_sub _ _
      _ ≤ |preShift (trajectory net x y η lam T) x i| +
          η * R * A * L * inputEnergy x := by
        rw [abs_mul]
        exact add_le_add (by nlinarith [abs_nonneg (preShift (trajectory net x y η lam T) x i)]) hc
      _ ≤ _ := by push_cast; linarith

private theorem linearized_update (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (r η lam : ℝ) (g : Fin m → ℝ) :
    linearizedForward net
      (fun i j => (1 - η * lam) * U i j - η * r * net.W₂ 0 i * g i * x j) x =
      (1 - η * lam) * linearizedForward net U x + η * lam * net.forward x -
        η * r * ∑ i, net.W₂ 0 i ^ 2 * deriv net.σ (preactivation net x i) *
          g i * inputEnergy x := by
  have hp : ∀ i, preShift
      (fun i j => (1 - η * lam) * U i j - η * r * net.W₂ 0 i * g i * x j) x i =
      (1 - η * lam) * preShift U x i - η * r * net.W₂ 0 i * g i * inputEnergy x := by
    intro i
    unfold preShift inputEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs : ∀ i, net.W₂ 0 i * deriv net.σ (preactivation net x i) *
      ((1 - η * lam) * preShift U x i - η * r * net.W₂ 0 i * g i * inputEnergy x) =
      (1 - η * lam) * (net.W₂ 0 i * deriv net.σ (preactivation net x i) * preShift U x i) -
      η * r * (net.W₂ 0 i ^ 2 * deriv net.σ (preactivation net x i) * g i * inputEnergy x) :=
    fun i => by ring
  simp only [linearizedForward, hp, hs, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem prediction_defect (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y η lam : ℝ) (U : Matrix (Fin m) (Fin d) ℝ) :
    linearizedForward net (regularizedStep net x y η lam U) x -
      predictionStep net x y η lam (linearizedForward net U x) =
      -η * (((atDisplacement net U).forward x - linearizedForward net U x) * scalarKernel net x +
        outputResidual (atDisplacement net U) x y * (crossKernel net x U - scalarKernel net x)) := by
  unfold regularizedStep
  rw [linearized_update]
  simp only [predictionStep, crossKernel, scalarKernel, outputResidual, pow_two, mul_assoc]
  ring

private theorem predictionStep_nonexpansive (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y η lam : ℝ) (hstep : |1 - η * (scalarKernel net x + lam)| ≤ 1) (a b : ℝ) :
    |predictionStep net x y η lam a - predictionStep net x y η lam b| ≤ |a - b| := by
  have he : predictionStep net x y η lam a - predictionStep net x y η lam b =
      (1 - η * (scalarKernel net x + lam)) * (a - b) := by unfold predictionStep; ring
  rw [he, abs_mul]
  nlinarith [abs_nonneg (a - b)]

private theorem accumulated_defect (F : ℝ → ℝ) (u : ℕ → ℝ) (C : ℝ)
    (hF : ∀ a b, |F a - F b| ≤ |a - b|) (T : ℕ)
    (hdef : ∀ t < T, |u (t + 1) - F (u t)| ≤ C) :
    |u T - F^[T] (u 0)| ≤ T * C := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hi := ih (fun t ht => hdef t (Nat.lt_succ_of_lt ht))
    have hd := hdef T (Nat.lt_succ_self T)
    rw [Function.iterate_succ_apply']
    have ht := abs_sub_le (u (T + 1)) (F (u T)) (F (F^[T] (u 0)))
    have hl := hF (u T) (F^[T] (u 0))
    push_cast
    linarith

private theorem step_sub_endpoint (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y η lam z : ℝ) (hlam : 0 < lam) :
    predictionStep net x y η lam z - endpoint net x y lam =
      (1 - η * (scalarKernel net x + lam)) * (z - endpoint net x y lam) := by
  have hn : scalarKernel net x + lam ≠ 0 := ne_of_gt (by linarith [scalarKernel_nonneg net x])
  unfold predictionStep endpoint
  field_simp
  ring

private theorem linearPrediction_error (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y η lam : ℝ) (hlam : 0 < lam) (T : ℕ) :
    |linearPrediction net x y η lam T - endpoint net x y lam| =
      |1 - η * (scalarKernel net x + lam)| ^ T * |net.forward x - endpoint net x y lam| := by
  induction T with
  | zero => simp [linearPrediction]
  | succ T ih =>
    have ht : linearPrediction net x y η lam (T + 1) =
        predictionStep net x y η lam (linearPrediction net x y η lam T) := by
      simp only [linearPrediction, Function.iterate_succ_apply']
    rw [ht, step_sub_endpoint net x y η lam _ hlam, abs_mul, ih, pow_succ]
    ring

private theorem shift_le (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ)
    {A L S : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hdecay : |1 - η * lam| ≤ 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hinit : |net.forward x - y| ≤ S) (T : ℕ) (i : Fin m) :
    |preShift (trajectory net x y η lam T) x i| ≤
      S * growth m η A L (inputEnergy x) ^ T := by
  have hE := inputEnergy_nonneg x
  have hq : 1 ≤ growth m η A L (inputEnergy x) := by
    unfold growth; exact le_add_of_nonneg_right (by positivity)
  induction T generalizing i with
  | zero => simpa [trajectory, preShift] using hS
  | succ t ih =>
    have hpow : 1 ≤ growth m η A L (inputEnergy x) ^ t := one_le_pow₀ hq
    have hs : S ≤ S * growth m η A L (inputEnergy x) ^ t := by nlinarith
    have hr : |outputResidual (atDisplacement net (trajectory net x y η lam t)) x y| ≤
        envelope m η A L (inputEnergy x) S t := by
      have hf := forward_change_le net x (trajectory net x y η lam t) hA hL hW hσ ih
      have ht := abs_sub_le ((atDisplacement net (trajectory net x y η lam t)).forward x)
        (net.forward x) y
      unfold outputResidual envelope
      nlinarith
    have hu : trajectory net x y η lam (t + 1) =
        regularizedStep net x y η lam (trajectory net x y η lam t) := by
      simp only [trajectory, Function.iterate_succ_apply']
    rw [hu, preShift_step]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hd : |1 - η * lam| * |preShift (trajectory net x y η lam t) x i| ≤
        S * growth m η A L (inputEnergy x) ^ t :=
      (mul_le_mul_of_nonneg_right hdecay (abs_nonneg _)).trans (by simpa using ih i)
    have hb : |η * outputResidual (atDisplacement net (trajectory net x y η lam t)) x y *
        net.W₂ 0 i * deriv net.σ (preactivation (atDisplacement net
          (trajectory net x y η lam t)) x i) * inputEnergy x| ≤
        η * envelope m η A L (inputEnergy x) S t * A * L * inputEnergy x := by
      have hR : 0 ≤ envelope m η A L (inputEnergy x) S t := by
        unfold envelope growth
        positivity
      simp only [abs_mul, abs_of_nonneg hη, abs_of_nonneg hE]
      gcongr
      · exact hW i
      · exact hσ _
    apply (add_le_add hd hb).trans
    simp only [envelope, pow_succ, growth]
    ring_nf
    exact le_rfl

private theorem residual_le (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) (y η lam : ℝ)
    {A L S : ℝ} (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hdecay : |1 - η * lam| ≤ 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hinit : |net.forward x - y| ≤ S) (T t : ℕ) (ht : t ≤ T) :
    |outputResidual (atDisplacement net (trajectory net x y η lam t)) x y| ≤
      envelope m η A L (inputEnergy x) S T := by
  have hE := inputEnergy_nonneg x
  have hq : 1 ≤ growth m η A L (inputEnergy x) := by
    unfold growth; exact le_add_of_nonneg_right (by positivity)
  have hp : 1 ≤ growth m η A L (inputEnergy x) ^ t := one_le_pow₀ hq
  have hs : S ≤ S * growth m η A L (inputEnergy x) ^ t := by nlinarith
  have hf := forward_change_le net x _ hA hL hW hσ
    (shift_le net x y η lam hη hA hL hS hdecay hW hσ hinit t)
  have htri := abs_sub_le ((atDisplacement net (trajectory net x y η lam t)).forward x)
    (net.forward x) y
  have hr : |outputResidual (atDisplacement net (trajectory net x y η lam t)) x y| ≤
      envelope m η A L (inputEnergy x) S t := by
    unfold outputResidual envelope
    nlinarith
  apply hr.trans
  unfold envelope
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq ht) (by positivity)

/-! ## 2. Closed Deterministic Endpoint Gap & Statistical Risk Theorems -/

theorem endpoint_initial_gap (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y lam : ℝ) (hlam : 0 < lam) :
    |net.forward x - endpoint net x y lam| ≤ |net.forward x - y| := by
  have hK := scalarKernel_nonneg net x
  have hd : 0 < scalarKernel net x + lam := by linarith
  have ha : 0 ≤ scalarKernel net x / (scalarKernel net x + lam) := div_nonneg hK hd.le
  have hb : scalarKernel net x / (scalarKernel net x + lam) ≤ 1 :=
    (div_le_one hd).mpr (by linarith)
  have he : net.forward x - endpoint net x y lam =
      (scalarKernel net x / (scalarKernel net x + lam)) * (net.forward x - y) := by
    unfold endpoint
    ring
  rw [he, abs_mul, abs_of_nonneg ha]
  nlinarith [abs_nonneg (net.forward x - y)]

/-- Fully discharged deterministic distance of the `T`-step single-example nonlinear network to
its centered initial-Jacobian ridge endpoint. -/
theorem trained_endpoint_gap (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (y η lam : ℝ) {A L M S : ℝ} (hlam : 0 < lam)
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hdecay : |1 - η * lam| ≤ 1)
    (hstep : |1 - η * (scalarKernel net x + lam)| ≤ 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hinit : |net.forward x - y| ≤ S) (T : ℕ) :
    |(atDisplacement net (trajectory net x y η lam T)).forward x - endpoint net x y lam| ≤
      gap T m η A L (envelope m η A L (inputEnergy x) S T) M (inputEnergy x)
        (scalarKernel net x) |1 - η * (scalarKernel net x + lam)| S := by
  have hE := inputEnergy_nonneg x
  let R := envelope m η A L (inputEnergy x) S T
  have hR : 0 ≤ R := by unfold R envelope growth; positivity
  let D : ℝ := T * (η * R * A * L * inputEnergy x)
  let B : ℝ := M * m * A * D ^ 2
  let G : ℝ := m * A ^ 2 * L * M * D * inputEnergy x
  have hres : ∀ t ≤ T, |outputResidual (atDisplacement net (trajectory net x y η lam t)) x y| ≤ R :=
    fun t ht => residual_le net x y η lam hη hA hL hS hdecay hW hσ hinit T t ht
  have hshift_all : ∀ t ≤ T, ∀ i : Fin m, |preShift (trajectory net x y η lam t) x i| ≤ D := by
    intro t ht i
    have ht' := iterate_preShift_le net x y η lam hη hA hR hdecay hW hσ t
      (fun s hs => hres s (Nat.le_of_lt (lt_of_lt_of_le hs ht))) i
    exact ht'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
  have hrem_all : ∀ t ≤ T, |(atDisplacement net (trajectory net x y η lam t)).forward x -
      linearizedForward net (trajectory net x y η lam t) x| ≤ B := by
    intro t ht
    apply (forward_remainder_le net _ x hM hLip).trans
    have hs : ∑ i, |net.W₂ 0 i| * |preShift (trajectory net x y η lam t) x i| ^ 2 ≤
        ∑ _ : Fin m, A * D ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (hW i) (pow_le_pow_left₀ (abs_nonneg _) (hshift_all t ht i) 2)
        (sq_nonneg _) hA
    have hb := mul_le_mul_of_nonneg_left hs hM
    simpa [B, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hb
  have hcross_all : ∀ t < T,
      |crossKernel net x (trajectory net x y η lam t) - scalarKernel net x| ≤ G := by
    intro t ht
    have hdiff : crossKernel net x (trajectory net x y η lam t) - scalarKernel net x =
        ∑ i, net.W₂ 0 i ^ 2 * deriv net.σ (preactivation net x i) *
          (deriv net.σ (preactivation (atDisplacement net (trajectory net x y η lam t)) x i) -
            deriv net.σ (preactivation net x i)) * inputEnergy x := by
      unfold crossKernel scalarKernel
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdiff]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hs : (∑ i, |net.W₂ 0 i ^ 2 * deriv net.σ (preactivation net x i) *
        (deriv net.σ (preactivation (atDisplacement net (trajectory net x y η lam t)) x i) -
          deriv net.σ (preactivation net x i)) * inputEnergy x|) ≤
        ∑ _ : Fin m, A ^ 2 * L * (M * D) * inputEnergy x := by
      apply Finset.sum_le_sum
      intro i _
      simp only [abs_mul, abs_pow, abs_of_nonneg hE]
      have hlip_i : |deriv net.σ (preactivation (atDisplacement net (trajectory net x y η lam t)) x i) -
          deriv net.σ (preactivation net x i)| ≤ M * D := by
        apply (hLip _ _).trans
        rw [preactivation_displacement, add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (hshift_all t (Nat.le_of_lt ht) i) hM
      have hW2 : |net.W₂ 0 i| ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hW i) 2
      have h1 : |net.W₂ 0 i| ^ 2 * |deriv net.σ (preactivation net x i)| ≤ A ^ 2 * L :=
        mul_le_mul hW2 (hσ _) (abs_nonneg _) (sq_nonneg _)
      have h2 : |net.W₂ 0 i| ^ 2 * |deriv net.σ (preactivation net x i)| *
          |deriv net.σ (preactivation (atDisplacement net (trajectory net x y η lam t)) x i) -
            deriv net.σ (preactivation net x i)| ≤ A ^ 2 * L * (M * D) :=
        mul_le_mul h1 hlip_i (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 hE
    simpa [G, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hs
  let u := fun t => linearizedForward net (trajectory net x y η lam t) x
  have hu0 : u 0 = net.forward x := by simp [u, trajectory, linearizedForward, preShift]
  have hd : ∀ t < T, |u (t + 1) - predictionStep net x y η lam (u t)| ≤
      η * (B * |scalarKernel net x| + R * G) := by
    intro t ht
    change |linearizedForward net (trajectory net x y η lam (t + 1)) x - _| ≤ _
    have ht' : trajectory net x y η lam (t + 1) =
        regularizedStep net x y η lam (trajectory net x y η lam t) := by
      simp only [trajectory, Function.iterate_succ_apply']
    rw [ht', prediction_defect, abs_mul, abs_neg, abs_of_nonneg hη]
    apply mul_le_mul_of_nonneg_left _ hη
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hrem_all t (Nat.le_of_lt ht)) (abs_nonneg _))
      (mul_le_mul (hres t (Nat.le_of_lt ht)) (hcross_all t ht) (abs_nonneg _) hR)
  have ha := accumulated_defect (predictionStep net x y η lam) u
    (η * (B * |scalarKernel net x| + R * G)) (predictionStep_nonexpansive net x y η lam hstep) T hd
  rw [hu0] at ha
  have hnl_lin : |(atDisplacement net (trajectory net x y η lam T)).forward x -
      linearPrediction net x y η lam T| ≤ B + T * η * (B * |scalarKernel net x| + R * G) := by
    have htri := abs_sub_le ((atDisplacement net (trajectory net x y η lam T)).forward x)
      (u T) (linearPrediction net x y η lam T)
    have hr := hrem_all T le_rfl
    change |u T - linearPrediction net x y η lam T| ≤ _ at ha
    dsimp [u] at htri ha
    nlinarith
  have htri_end := abs_sub_le ((atDisplacement net (trajectory net x y η lam T)).forward x)
    (linearPrediction net x y η lam T) (endpoint net x y lam)
  rw [linearPrediction_error net x y η lam hlam] at htri_end
  have hend_le : |1 - η * (scalarKernel net x + lam)| ^ T * |net.forward x - endpoint net x y lam| ≤
      |1 - η * (scalarKernel net x + lam)| ^ T * S :=
    mul_le_mul_of_nonneg_left ((endpoint_initial_gap net x y lam hlam).trans hinit) (by positivity)
  unfold gap
  dsimp only
  linarith

/-- Exact bias–variance identity for any finite probability distribution. -/
theorem affine_noise_mse {Ω : Type*} [Fintype Ω] (p z : Ω → ℝ)
    (hmass : ∑ w, p w = 1) (hmean : ∑ w, p w * z w = 0)
    (σ : ℝ) (hvar : ∑ w, p w * z w ^ 2 = σ ^ 2) (b a : ℝ) :
    ∑ w, p w * (b + a * z w) ^ 2 = b ^ 2 + a ^ 2 * σ ^ 2 := by
  have he (w : Ω) : p w * (b + a * z w) ^ 2 =
      b ^ 2 * p w + (2 * b * a) * (p w * z w) + a ^ 2 * (p w * z w ^ 2) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hmass, hmean, hvar]
  ring

/-- Expected squared error of the actual `T`-step nonlinear two-layer MLP on one fixed input
under bounded mean-zero finitely supported label noise. -/
theorem expected_mse (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (target η lam : ℝ) {A L M Z : ℝ} (hlam : 0 < lam)
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hdecay : |1 - η * lam| ≤ 1)
    (hstep : |1 - η * (scalarKernel net x + lam)| ≤ 1)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    {Ω : Type*} [Fintype Ω] (p z : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hmass : ∑ w, p w = 1) (hmean : ∑ w, p w * z w = 0)
    (σ : ℝ) (hvar : ∑ w, p w * z w ^ 2 = σ ^ 2)
    (hz : ∀ w, |z w| ≤ Z) (T : ℕ) :
    ∑ w, p w * ((atDisplacement net
      (trajectory net x (target + z w) η lam T)).forward x - target) ^ 2 ≤
      2 * ((lam / (scalarKernel net x + lam)) ^ 2 * (net.forward x - target) ^ 2 +
        (scalarKernel net x / (scalarKernel net x + lam)) ^ 2 * σ ^ 2) +
      2 * (gap T m η A L
        (envelope m η A L (inputEnergy x) (|net.forward x - target| + Z) T) M
        (inputEnergy x) (scalarKernel net x) |1 - η * (scalarKernel net x + lam)|
        (|net.forward x - target| + Z)) ^ 2 := by
  let S := |net.forward x - target| + Z
  let δ := gap T m η A L (envelope m η A L (inputEnergy x) S T) M (inputEnergy x)
    (scalarKernel net x) |1 - η * (scalarKernel net x + lam)| S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hclose (w : Ω) : |(atDisplacement net
      (trajectory net x (target + z w) η lam T)).forward x -
      endpoint net x (target + z w) lam| ≤ δ := by
    apply trained_endpoint_gap net x (target + z w) η lam hlam hη hA hL hM hS
      hdecay hstep hW hσ hLip _ T
    apply (abs_sub_le (net.forward x) target (target + z w)).trans
    simpa [S] using add_le_add (le_refl |net.forward x - target|) (hz w)
  have hδ : 0 ≤ δ := by
    have hE := inputEnergy_nonneg x
    dsimp [δ, gap, envelope, growth]
    positivity
  have hpoint (w : Ω) : ((atDisplacement net
      (trajectory net x (target + z w) η lam T)).forward x - target) ^ 2 ≤
      2 * (endpoint net x (target + z w) lam - target) ^ 2 + 2 * δ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using sq_norm_le_double
      ((atDisplacement net (trajectory net x (target + z w) η lam T)).forward x)
      (endpoint net x (target + z w) lam) target hδ (hclose w)
  have hd : scalarKernel net x + lam ≠ 0 := ne_of_gt (by linarith [scalarKernel_nonneg net x])
  have he (w : Ω) : endpoint net x (target + z w) lam - target =
      lam / (scalarKernel net x + lam) * (net.forward x - target) +
        (scalarKernel net x / (scalarKernel net x + lam)) * z w := by
    unfold endpoint
    field_simp
    ring
  have hr : (∑ w, p w * (endpoint net x (target + z w) lam - target) ^ 2) =
      (lam / (scalarKernel net x + lam)) ^ 2 * (net.forward x - target) ^ 2 +
        (scalarKernel net x / (scalarKernel net x + lam)) ^ 2 * σ ^ 2 := by
    simp_rw [he]
    rw [affine_noise_mse p z hmass hmean σ hvar, mul_pow]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => mul_le_mul_of_nonneg_left (hpoint w) (hp w))
  have hsum : (∑ w, p w * (2 * (endpoint net x (target + z w) lam - target) ^ 2 +
      2 * δ ^ 2)) = 2 * (∑ w, p w * (endpoint net x (target + z w) lam - target) ^ 2) +
        2 * δ ^ 2 := by
    simp_rw [mul_add, ← mul_assoc, mul_comm (p _) 2, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmass]
    ring
  rw [hsum, hr] at hs
  exact hs

/-! ## 3. First-Class `Problems.TheoremFamily` Record -/

/-- Setup record for single-observation closed nonlinear MLP expected risk. -/
structure SingleInputMLPRiskInstance (d m : ℕ) (Ω : Type*) [Fintype Ω] where
  net : SmoothTwoLayerMLP d m
  x : Fin d → ℝ
  target : ℝ
  η : ℝ
  lam : ℝ
  A : ℝ
  L : ℝ
  M : ℝ
  Z : ℝ
  p : Ω → ℝ
  z : Ω → ℝ
  σ : ℝ
  T : ℕ

/-- Admissible region for `SingleInputMLPRiskInstance`. -/
def singleInputMLPRiskRegion (d m : ℕ) (Ω : Type*) [Fintype Ω] :
    Set (SingleInputMLPRiskInstance d m Ω) :=
  {s | 0 < s.lam ∧ 0 ≤ s.η ∧ 0 ≤ s.A ∧ 0 ≤ s.L ∧ 0 ≤ s.M ∧ 0 ≤ s.Z ∧
    |1 - s.η * s.lam| ≤ 1 ∧ |1 - s.η * (scalarKernel s.net s.x + s.lam)| ≤ 1 ∧
    (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
    (∀ u, |deriv s.net.σ u| ≤ s.L) ∧
    (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
    (∀ w, 0 ≤ s.p w) ∧ ∑ w, s.p w = 1 ∧ ∑ w, s.p w * s.z w = 0 ∧
    ∑ w, s.p w * s.z w ^ 2 = s.σ ^ 2 ∧ (∀ w, |s.z w| ≤ s.Z)}

/-- First-class `TheoremFamily` packaging `expected_mse`. -/
def singleInputMLPRiskFamily (d m : ℕ) (Ω : Type*) [Fintype Ω] :
    TheoremFamily (SingleInputMLPRiskInstance d m Ω) where
  region := singleInputMLPRiskRegion d m Ω
  conclusion := fun s =>
    ∑ w, s.p w * ((atDisplacement s.net
      (trajectory s.net s.x (s.target + s.z w) s.η s.lam s.T)).forward s.x - s.target) ^ 2 ≤
      2 * ((s.lam / (scalarKernel s.net s.x + s.lam)) ^ 2 * (s.net.forward s.x - s.target) ^ 2 +
        (scalarKernel s.net s.x / (scalarKernel s.net s.x + s.lam)) ^ 2 * s.σ ^ 2) +
      2 * (gap s.T m s.η s.A s.L
        (envelope m s.η s.A s.L (inputEnergy s.x) (|s.net.forward s.x - s.target| + s.Z) s.T) s.M
        (inputEnergy s.x) (scalarKernel s.net s.x)
        |1 - s.η * (scalarKernel s.net s.x + s.lam)|
        (|s.net.forward s.x - s.target| + s.Z)) ^ 2
  family := .generalization
  signature := {
    observable := .populationRisk
    operator := .valueBound
    quantifier := .expectation
    modality := .upper
  }
  proved := fun s hs => by
    rcases hs with ⟨hlam, hη, hA, hL, hM, hZ, hdec, hstep, hW, hσ, hLip, hp, hmass, hmean, hvar, hz⟩
    exact expected_mse s.net s.x s.target s.η s.lam hlam hη hA hL hM hZ
      hdec hstep hW hσ hLip s.p s.z hp hmass hmean s.σ hvar hz s.T

end OpenTheory.Theorems.Generalization.MLPRisk
