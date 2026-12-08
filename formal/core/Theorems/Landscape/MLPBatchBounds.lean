import Theorems.Generalization.MLPFixedDesign
import Objects.Architecture.EuclideanPack
import Objects.Derived
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-! # Dataset-Wide Taylor Remainder & Jacobian-Drift Bounds (`Theorems/Landscape/MLPBatchBounds.lean`)

Layer 5 (`Theorems.Landscape.MLPBatchBounds`) consolidates the local landscape regularity bounds
for first-layer displacement `U` of a `SmoothTwoLayerMLP d m` across arbitrary fixed datasets
`X : Fin n → Fin d → ℝ` (folding `forward_remainder_le` from legacy `MLPTrajectory` and
`forward_change_le` from legacy `MLPResidual`), bridged directly to
`Objects.Derived.tangentLinearizedPredictor` and `Problems.TheoremFamily`.
-/

noncomputable section

open OpenTheory.Objects.Derived OpenTheory.Problems
open OpenTheory.Theorems.Generalization.MLPFixedDesign
open scoped BigOperators RealInnerProductSpace

namespace OpenTheory.Theorems.Landscape.MLPBatchBounds

variable {d m n : ℕ}

/-! ## 1. Folded Single-Example Taylor Remainder & Lipschitz Output Change -/

/-- Global first-order Taylor remainder for a single input `x` (folded from legacy `MLPTrajectory`). -/
theorem forward_remainder_le (net : SmoothTwoLayerMLP d m) (U : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|) :
    |(atDisplacement net U).forward x - linearizedForward net U x| ≤
      M * ∑ i, |net.W₂ 0 i| * |preShift U x i| ^ 2 := by
  have heq : (atDisplacement net U).forward x - linearizedForward net U x =
      ∑ i, net.W₂ 0 i *
        (net.σ (preactivation net x i + preShift U x i) -
          net.σ (preactivation net x i) -
          deriv net.σ (preactivation net x i) * preShift U x i) := by
    simp only [SmoothTwoLayerMLP.forward, linearizedForward, atDisplacement]
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hp : preactivation { net with W₁ := net.W₁ + U } x i =
        preactivation net x i + preShift U x i :=
      preactivation_displacement net U x i
    rw [hp]
    ring
  rw [heq, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  have h := abs_quadratic_remainder net.σ net.differentiable hM hLip
    (preactivation net x i + preShift U x i) (preactivation net x i)
  simp only [add_sub_cancel_left] at h
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (net.W₂ 0 i))]

/-- Output Lipschitz change under bounded preactivation shifts (folded from legacy `MLPResidual`). -/
theorem forward_change_le (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) {A L D : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A) (hσ : ∀ u, |deriv net.σ u| ≤ L)
    (hD : ∀ i, |preShift U x i| ≤ D) :
    |(atDisplacement net U).forward x - net.forward x| ≤ m * A * L * D := by
  have hact (a b : ℝ) : |net.σ a - net.σ b| ≤ L * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u (_ : u ∈ Set.univ) => net.differentiable u)
        (fun u _ => show ‖deriv net.σ u‖ ≤ L from hσ u)
        (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ b) (Set.mem_univ a)
  unfold SmoothTwoLayerMLP.forward
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin m, A * (L * D) := by
      apply Finset.sum_le_sum
      intro i _
      change |net.W₂ 0 i * net.σ _ - net.W₂ 0 i * net.σ _| ≤ _
      rw [← mul_sub, abs_mul]
      apply mul_le_mul (hW i) _ (abs_nonneg _) hA
      apply (hact _ _).trans
      rw [preactivation_displacement, add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (hD i) hL
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## 2. Exact Bridge to `Objects.Derived.tangentLinearizedPredictor` -/

/-- Matrix view of a flattened first-layer displacement `u : Parameters (m * d)`. -/
private def unflattenMat (u : Parameters (m * d)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j => u (finProdFinEquiv (i, j))

/-- Exact Fréchet gradient of the displaced scalar network `u ↦ (atDisplacement net U).forward x`
at `u = 0` equals `features net x`. -/
theorem hasGradientAt_displaced_forward_zero (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ) :
    HasParamGrad
      (fun u : Parameters (m * d) =>
        (atDisplacement net (Matrix.of fun i j => u (finProdFinEquiv (i, j)))).forward x)
      (features net x) 0 := by
  rw [HasParamGrad, hasGradientAt_iff_hasFDerivAt]
  let coord (i : Fin m) (j : Fin d) : Parameters (m * d) →L[ℝ] ℝ :=
    EuclideanSpace.proj (finProdFinEquiv (i, j))
  have hpre : ∀ i : Fin m,
      HasFDerivAt
        (fun u : Parameters (m * d) =>
          preactivation (atDisplacement net (unflattenMat u)) x i)
        (∑ j : Fin d, (x j) • coord i j) 0 := by
    intro i
    have hfun : (fun u : Parameters (m * d) =>
        preactivation (atDisplacement net (unflattenMat u)) x i) =
        fun u => preactivation net x i + ∑ j : Fin d, x j * coord i j u := by
      funext u
      rw [preactivation_displacement]
      congr 1
      unfold preShift unflattenMat
      refine Finset.sum_congr rfl fun j _ => ?_
      change u (finProdFinEquiv (i, j)) * x j = x j * u (finProdFinEquiv (i, j))
      ring
    rw [hfun]
    have hsum : HasFDerivAt (fun u : Parameters (m * d) => ∑ j : Fin d, x j * coord i j u)
        (∑ j : Fin d, (x j) • coord i j) 0 :=
      HasFDerivAt.fun_sum fun j _ => by
        simpa [smul_eq_mul] using (coord i j).hasFDerivAt.const_mul (x j)
    exact hsum.const_add (preactivation net x i)
  have hf : HasFDerivAt
      (fun u : Parameters (m * d) =>
        (atDisplacement net (unflattenMat u)).forward x)
      (∑ i : Fin m, (net.W₂ 0 i * deriv net.σ (preactivation net x i)) •
        (∑ j : Fin d, (x j) • coord i j)) 0 := by
    have hfeq : (fun u : Parameters (m * d) => (atDisplacement net (unflattenMat u)).forward x) =
        fun u => ∑ i : Fin m, net.W₂ 0 i *
          net.σ (preactivation (atDisplacement net (unflattenMat u)) x i) := rfl
    rw [hfeq]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h0 : preactivation (atDisplacement net (unflattenMat (0 : Parameters (m * d)))) x i =
        preactivation net x i := by
      rw [preactivation_displacement]
      have hz : preShift (unflattenMat (0 : Parameters (m * d))) x i = 0 := by
        unfold preShift unflattenMat
        simp
      rw [hz, add_zero]
    have hact : HasDerivAt net.σ (deriv net.σ (preactivation net x i))
        (preactivation (atDisplacement net (unflattenMat (0 : Parameters (m * d)))) x i) := by
      rw [h0]
      exact (net.differentiable _).hasDerivAt
    have hcomp := hact.comp_hasFDerivAt (0 : Parameters (m * d)) (hpre i)
    have hmul := hcomp.const_mul (net.W₂ 0 i)
    simpa only [Function.comp_def, smul_smul, mul_assoc] using hmul
  have heq : (∑ i : Fin m, (net.W₂ 0 i * deriv net.σ (preactivation net x i)) •
      (∑ j : Fin d, (x j) • coord i j)) =
      (InnerProductSpace.toDual ℝ (Parameters (m * d))) (features net x) := by
    ext u
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Real.inner_apply, coord]
    change (∑ i : Fin m, net.W₂ 0 i * deriv net.σ (preactivation net x i) *
        ∑ j : Fin d, x j * u (finProdFinEquiv (i, j))) =
      ∑ k : Fin (m * d),
        (net.W₂ 0 (finProdFinEquiv.symm k).1 *
          deriv net.σ (preactivation net x (finProdFinEquiv.symm k).1) *
          x (finProdFinEquiv.symm k).2) * u k
    rw [← (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).sum_comp
      (fun k => (net.W₂ 0 (finProdFinEquiv.symm k).1 *
        deriv net.σ (preactivation net x (finProdFinEquiv.symm k).1) *
        x (finProdFinEquiv.symm k).2) * u k)]
    rw [Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [heq] at hf

/-- Exact identification of `predict net X (flatten U) r` with
`Objects.Derived.tangentLinearizedPredictor` evaluated at `θ₀ = 0`, `Δθ = flatten U`. -/
theorem predict_flatten_eq_tangentLinearizedPredictor (net : SmoothTwoLayerMLP d m)
    (X : Fin n → Fin d → ℝ) (U : Matrix (Fin m) (Fin d) ℝ) (r : Fin n) :
    predict net X (flatten U) r =
      tangentLinearizedPredictor
        (fun (u : Parameters (m * d)) (x : Fin d → ℝ) =>
          (atDisplacement net (Matrix.of fun i j => u (finProdFinEquiv (i, j)))).forward x)
        0 (flatten U) (X r) := by
  have hgrad : gradient
      (fun u : Parameters (m * d) =>
        (atDisplacement net (Matrix.of fun i j => u (finProdFinEquiv (i, j)))).forward (X r)) 0 =
      features net (X r) :=
    (hasGradientAt_displaced_forward_zero net (X r)).gradient
  have h0 : (atDisplacement net (Matrix.of fun i j => (0 : Parameters (m * d)) (finProdFinEquiv (i, j)))).forward (X r) =
      net.forward (X r) := by
    unfold SmoothTwoLayerMLP.forward preactivation atDisplacement
    simp
  unfold tangentLinearizedPredictor
  dsimp only
  rw [h0, hgrad]
  rfl

/-! ## 3. Dataset-Wide Taylor Remainder & Jacobian-Drift Estimates -/

/-- Displaced network output vector across all observations `X`. -/
def output (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) : Parameters n :=
  initialOutput (atDisplacement net U) X

private theorem norm_le_of_coordinates (v : Parameters n) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ r, |v r| ≤ B) : ‖v‖ ≤ Real.sqrt n * B := by
  have hs : ‖v‖ ^ 2 ≤ n * B ^ 2 := by
    rw [parameters_norm_sq]
    calc
      _ ≤ ∑ _ : Fin n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro r _
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hB] using hv r)
      _ = _ := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using hs

/-- Vector Taylor remainder across every observation (arbitrary correlated inputs). -/
theorem output_remainder_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) {A M D : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hshift : ∀ r i, |preShift U (X r) i| ≤ D) :
    ‖output net X U - predict net X (flatten U)‖ ≤
      Real.sqrt n * (M * m * A * D ^ 2) := by
  apply norm_le_of_coordinates _ (by positivity)
  intro r
  change |(atDisplacement net U).forward (X r) - predict net X (flatten U) r| ≤ _
  rw [predict_flatten]
  apply (forward_remainder_le net U (X r) hM hLip).trans
  have hs : (∑ i, |net.W₂ 0 i| * |preShift U (X r) i| ^ 2) ≤ m * (A * D ^ 2) := by
    calc
      _ ≤ ∑ _ : Fin m, A * D ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul (hW i)
          (pow_le_pow_left₀ (abs_nonneg _) (hshift r i) 2) (sq_nonneg _) hA
      _ = _ := by simp
  calc
    _ ≤ M * (m * (A * D ^ 2)) := mul_le_mul_of_nonneg_left hs hM
    _ = _ := by ring

private theorem flatten_outer_norm_sq (a : Fin m → ℝ) (x : Fin d → ℝ) :
    ‖flatten (fun i j => a i * x j)‖ ^ 2 = ∑ i, a i ^ 2 * inputEnergy x := by
  rw [parameters_norm_sq]
  change (∑ k : Fin (m * d), (a (finProdFinEquiv.symm k).1 *
    x (finProdFinEquiv.symm k).2) ^ 2) = _
  rw [(finProdFinEquiv.symm : Fin (m * d) ≃ Fin m × Fin d).sum_comp
    (fun p => (a p.1 * x p.2) ^ 2), Fintype.sum_prod_type]
  simp only [mul_pow, inputEnergy, Finset.mul_sum]

/-- Each Jacobian row drifts linearly with the hidden preactivation displacement. -/
theorem features_drift_le (net : SmoothTwoLayerMLP d m) (x : Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ)
    {A M D E : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hshift : ∀ i, |preShift U x i| ≤ D) (hx : inputEnergy x ≤ E) :
    ‖features (atDisplacement net U) x - features net x‖ ≤
      Real.sqrt m * A * M * D * Real.sqrt E := by
  let a : Fin m → ℝ := fun i => net.W₂ 0 i *
    (deriv net.σ (preactivation (atDisplacement net U) x i) -
      deriv net.σ (preactivation net x i))
  have he : features (atDisplacement net U) x - features net x =
      flatten (fun i j => a i * x j) := by
    ext k
    change (net.W₂ 0 (finProdFinEquiv.symm k).1 *
        deriv net.σ (preactivation (atDisplacement net U) x (finProdFinEquiv.symm k).1) *
          x (finProdFinEquiv.symm k).2) -
      (net.W₂ 0 (finProdFinEquiv.symm k).1 *
        deriv net.σ (preactivation net x (finProdFinEquiv.symm k).1) *
          x (finProdFinEquiv.symm k).2) = _
    dsimp [flatten, a]
    ring
  have ha (i : Fin m) : |a i| ≤ A * M * D := by
    have hd : |deriv net.σ (preactivation (atDisplacement net U) x i) -
        deriv net.σ (preactivation net x i)| ≤ M * D := by
      apply (hLip _ _).trans
      rw [preactivation_displacement, add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (hshift i) hM
    dsimp [a]
    rw [abs_mul]
    exact (mul_le_mul (hW i) hd (abs_nonneg _) hA).trans_eq (by ring)
  have hs : ‖features (atDisplacement net U) x - features net x‖ ^ 2 ≤
      m * (A * M * D) ^ 2 * E := by
    rw [he, flatten_outer_norm_sq]
    calc
      _ ≤ ∑ _ : Fin m, (A * M * D) ^ 2 * E := by
        apply Finset.sum_le_sum
        intro i _
        have hi : a i ^ 2 ≤ (A * M * D) ^ 2 :=
          sq_le_sq.mpr (by simpa [abs_of_nonneg (show 0 ≤ A * M * D by positivity)] using ha i)
        exact mul_le_mul hi hx (inputEnergy_nonneg x) (sq_nonneg _)
      _ = _ := by simp [mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hE, mul_assoc] using hs

/-- The whole design difference is itself an observation operator. -/
theorem design_sub_eq (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) :
    design (atDisplacement net U) X - design net X =
      Dataset.observation (fun r =>
        (features (atDisplacement net U) (X r) - features net (X r), (0 : ℝ))) := by
  ext u r
  change ⟪features (atDisplacement net U) (X r), u⟫ - ⟪features net (X r), u⟫ = _
  exact (inner_sub_left _ _ _).symm

/-- Operator-norm Jacobian drift across the full dataset `X`. -/
theorem design_drift_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ)
    {A M D E : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hshift : ∀ r i, |preShift U (X r) i| ≤ D) (hX : ∀ r, inputEnergy (X r) ≤ E) :
    ‖design (atDisplacement net U) X - design net X‖ ≤
      Real.sqrt n * (Real.sqrt m * A * M * D * Real.sqrt E) := by
  rw [design_sub_eq]
  exact Dataset.observation_opNorm_le _ _ (by positivity)
    (fun r => features_drift_le net (X r) U hA hM hD hE hW hLip (hshift r) (hX r))

private theorem adjoint_residual_bound {p : ℕ}
    (J K : Parameters p →L[ℝ] Parameters n) (f l y : Parameters n)
    {B G R : ℝ} (hG : 0 ≤ G)
    (hB : ‖f - l‖ ≤ B) (hK : ‖K - J‖ ≤ G) (hR : ‖f - y‖ ≤ R) :
    ‖K.adjoint (f - y) - J.adjoint (l - y)‖ ≤ ‖J‖ * B + G * R := by
  have he : K.adjoint (f - y) - J.adjoint (l - y) =
      J.adjoint (f - l) + (K - J).adjoint (f - y) := by
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have h := J.adjoint.le_opNorm (f - l)
    simp only [LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
  · have h := (K - J).adjoint.le_opNorm (f - y)
    simp only [LinearIsometryEquiv.norm_map] at h
    exact h.trans (mul_le_mul hK hR (norm_nonneg _) hG)

/-- Discrepancy between the displaced and initial batch Jacobian-transpose residual terms. -/
theorem adjoint_residual_gap_le (net : SmoothTwoLayerMLP d m) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin m) (Fin d) ℝ) (y : Parameters n) {A M D E R : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hW : ∀ i, |net.W₂ 0 i| ≤ A)
    (hLip : ∀ a b, |deriv net.σ a - deriv net.σ b| ≤ M * |a - b|)
    (hshift : ∀ r i, |preShift U (X r) i| ≤ D) (hX : ∀ r, inputEnergy (X r) ≤ E)
    (hres : ‖output net X U - y‖ ≤ R) :
    ‖(design (atDisplacement net U) X).adjoint (output net X U - y) -
      (design net X).adjoint (predict net X (flatten U) - y)‖ ≤
      ‖design net X‖ * (Real.sqrt n * (M * m * A * D ^ 2)) +
        (Real.sqrt n * (Real.sqrt m * A * M * D * Real.sqrt E)) * R := by
  exact adjoint_residual_bound _ _ _ _ _ (by positivity)
    (output_remainder_le net X U hA hM hW hLip hshift)
    (design_drift_le net X U hA hM hD hE hW hLip hshift hX) hres

/-! ## 4. First-Class `Problems.TheoremFamily` Record -/

/-- Setup record for dataset-wide landscape Taylor-remainder and Jacobian-drift bounds. -/
structure BatchLandscapeInstance (d m n : ℕ) where
  net : SmoothTwoLayerMLP d m
  X : Fin n → Fin d → ℝ
  U : Matrix (Fin m) (Fin d) ℝ
  A : ℝ
  M : ℝ
  D : ℝ
  E : ℝ

/-- Admissible region for `BatchLandscapeInstance`. -/
def batchLandscapeRegion (d m n : ℕ) : Set (BatchLandscapeInstance d m n) :=
  {s | 0 ≤ s.A ∧ 0 ≤ s.M ∧ 0 ≤ s.D ∧ 0 ≤ s.E ∧
    (∀ i, |s.net.W₂ 0 i| ≤ s.A) ∧
    (∀ a b, |deriv s.net.σ a - deriv s.net.σ b| ≤ s.M * |a - b|) ∧
    (∀ r i, |preShift s.U (s.X r) i| ≤ s.D) ∧
    (∀ r, inputEnergy (s.X r) ≤ s.E)}

/-- First-class `TheoremFamily` packaging dataset-wide Taylor remainder and Jacobian drift. -/
def batchLandscapeBoundsFamily (d m n : ℕ) : TheoremFamily (BatchLandscapeInstance d m n) where
  region := batchLandscapeRegion d m n
  conclusion := fun s =>
    ‖output s.net s.X s.U - predict s.net s.X (flatten s.U)‖ ≤
      Real.sqrt n * (s.M * m * s.A * s.D ^ 2) ∧
    ‖design (atDisplacement s.net s.U) s.X - design s.net s.X‖ ≤
      Real.sqrt n * (Real.sqrt m * s.A * s.M * s.D * Real.sqrt s.E)
  family := .landscape
  signature := {
    observable := .landscapeGeometry
    operator := .sensitivityShift
    quantifier := .deterministic
    modality := .upper
  }
  proved := fun s hs =>
    ⟨output_remainder_le s.net s.X s.U hs.1 hs.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1,
     design_drift_le s.net s.X s.U hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
       hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2⟩

end OpenTheory.Theorems.Landscape.MLPBatchBounds
