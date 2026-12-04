import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Generative.CoupledStabilityAndRobustness
import Theory.Instances.ModArith.RelabelledModAddNeural
import Theory.Instances.ModArith.ModArithArchitectures

/-! # Modular-Addition Softmax Alignment & Certified Adversarial Perturbation Robustness

Layer-3 Modular Addition specialization split from `Theory.Generative.CoupledStabilityAndRobustness`:
* Exact agreement `softmaxCELoss_eq_relabelModAdd` on `ZMod p`.
* Certified `ℓ₂` and `ℓ_∞` perturbation robustness radii and sharp `√2` adversarial attacks for
  Task 1 (`fourierQuadMLP`) and Task 2 (`foldModHead ∘ fourierQuadMLP`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Instances.ModArith.Robustness

open OpenTheory.Assumptions
open OpenTheory.Generative
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Generative.CoupledStabilityAndRobustness

/-- Exact agreement with `RelabelledModAddNeural.softmaxCrossEntropyLoss` on `ZMod p`. -/
theorem softmaxCELoss_eq_relabelModAdd {p : ℕ} [NeZero p] (z : ZMod p → ℝ) (y : ZMod p) :
    softmaxCELoss z y = RelabelledModAddNeural.softmaxCrossEntropyLoss z y := by
  unfold softmaxCELoss RelabelledModAddNeural.softmaxCrossEntropyLoss
  rfl

/-! ## Section 4: Adversarial Perturbation Robustness (`ℓ_2` / `ℓ_∞` Certified Margin Radius & `√2` Attack) -/

section AdversarialRobustness

/-- Squared Euclidean `ℓ_2` norm on `ZMod p → ℝ`. -/
def l2NormSqVec {p : ℕ} [NeZero p] (v : ZMod p → ℝ) : ℝ :=
  ∑ i : ZMod p, (v i) ^ 2

/-- Euclidean `ℓ_2` norm `√(∑ i, (v i)^2)` on `ZMod p → ℝ`. -/
def l2NormVec {p : ℕ} [NeZero p] (v : ZMod p → ℝ) : ℝ :=
  Real.sqrt (l2NormSqVec v)

/-- Continuous-input hidden layer of `QuadMLP p m` evaluated on arbitrary real input vectors
`(x, y) : (ZMod p → ℝ) × (ZMod p → ℝ)`. -/
def quadHiddenVec {p m : ℕ} [NeZero p] (θ : QuadMLP p m)
    (x y : ZMod p → ℝ) (j : Fin m) : ℝ :=
  ((∑ i : ZMod p, θ.W1 j i * x i) + (∑ i : ZMod p, θ.W2 j i * y i)) ^ 2

/-- Continuous-input output logits of `QuadMLP p m` evaluated on arbitrary real input vectors
`(x, y) : (ZMod p → ℝ) × (ZMod p → ℝ)`. -/
def quadLogitsVec {p m : ℕ} [NeZero p] (θ : QuadMLP p m)
    (x y : ZMod p → ℝ) (c : ZMod p) : ℝ :=
  ∑ j : Fin m, θ.U c j * quadHiddenVec θ x y j

/-- On clean one-hot inputs `(oneHot a, oneHot b)`, `quadLogitsVec` coincides identically with
`ModArithArchitectures.quadLogits`. -/
theorem quadLogitsVec_oneHot_eq {p m : ℕ} [NeZero p] (θ : QuadMLP p m)
    (a b c : ZMod p) :
    quadLogitsVec θ (oneHot a) (oneHot b) c = quadLogits θ (a, b) c := by
  unfold quadLogitsVec quadLogits quadHiddenVec
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [quadHidden_eq_oneHot]

private lemma fourierQuadMLP_W1_abs_le_one {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (j : Fin (4 * p)) (i : ZMod p) :
    |(fourierQuadMLP π).W1 j i| ≤ 1 := by
  unfold fourierQuadMLP
  dsimp only
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

private lemma fourierQuadMLP_W2_abs_le_one {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (j : Fin (4 * p)) (i : ZMod p) :
    |(fourierQuadMLP π).W2 j i| ≤ 1 := by
  unfold fourierQuadMLP
  dsimp only
  split
  · exact Real.abs_cos_le_one _
  · rw [abs_neg]; exact Real.abs_sin_le_one _
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

private lemma fourierQuadMLP_U_l1_le {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p)) (c : ZMod p) :
    ∑ j : Fin (4 * p), |(fourierQuadMLP π).U c j| ≤ (5 / 2 : ℝ) * (p : ℝ) := by
  rw [← Equiv.sum_comp (quadIdxEquiv p), Fintype.sum_prod_type]
  let S : ℝ := ∑ k' : Fin p,
    (Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c))
  have hS_abs : |S| ≤ 2 * (p : ℝ) := by
    calc
      |S| ≤ ∑ k' : Fin p, |Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k' : Fin p, (2 : ℝ) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            calc
              |Real.cos (fourierAngle π k' c) + Real.sin (fourierAngle π k' c)|
                  ≤ |Real.cos (fourierAngle π k' c)| + |Real.sin (fourierAngle π k' c)| :=
                    abs_add_le _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
              _ = 2 := by norm_num
      _ = 2 * (p : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hterm : ∀ (k : Fin p) (r : Fin 4),
      |(fourierQuadMLP π).U c (quadIdxEquiv p (k, r))| ≤
        (1 / 2 : ℝ) + (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) := by
    intro k r
    have hU : (fourierQuadMLP π).U c (quadIdxEquiv p (k, r)) =
        (if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) -
        (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0) := by
      simp [fourierQuadMLP, S]
    rw [hU]
    have hbase :
        |if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)| ≤ (1 / 2 : ℝ) := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [Real.abs_cos_le_one (fourierAngle π k c)]
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [Real.abs_sin_le_one (fourierAngle π k c)]
    have hcorr :
        |if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0| =
          if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0 := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      · simp
    calc
      |(if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
          else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)) -
        (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0)|
          ≤ |if r.val < 2 then (1 / 2 : ℝ) * Real.cos (fourierAngle π k c)
              else (1 / 2 : ℝ) * Real.sin (fourierAngle π k c)| +
            |if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * S else 0| := abs_sub _ _
      _ ≤ (1 / 2 : ℝ) + (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) := by
            rw [hcorr]
            exact add_le_add hbase le_rfl
  calc
    ∑ k : Fin p, ∑ r : Fin 4, |(fourierQuadMLP π).U c (quadIdxEquiv p (k, r))|
        ≤ ∑ k : Fin p, ∑ r : Fin 4,
            ((1 / 2 : ℝ) + (if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0)) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ => hterm k r
    _ = 2 * (p : ℝ) + (1 / 4 : ℝ) * |S| := by
          simp_rw [Finset.sum_add_distrib]
          have hbase_sum : (∑ _k : Fin p, ∑ _r : Fin 4, (1 / 2 : ℝ)) = 2 * (p : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hcorr_sum :
              (∑ k : Fin p, ∑ r : Fin 4,
                if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) = (1 / 4 : ℝ) * |S| := by
            let k0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
            have hinner : ∀ k : Fin p,
                (∑ r : Fin 4, if k.val = 0 ∧ r.val = 0 then (1 / 4 : ℝ) * |S| else 0) =
                  if k = k0 then (1 / 4 : ℝ) * |S| else 0 := by
              intro k
              rw [Fin.sum_univ_four]
              by_cases hk : k = k0
              · subst hk; simp [k0]
              · have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
                simp [hk, hne]
            simp_rw [hinner]
            simp
          rw [hbase_sum, hcorr_sum]
    _ ≤ 2 * (p : ℝ) + (1 / 4 : ℝ) * (2 * (p : ℝ)) := by linarith
    _ = (5 / 2 : ℝ) * (p : ℝ) := by ring

/-- **Quantitative Logit Perturbation Bound for `fourierQuadMLP`:**
under any additive input perturbations `(δ_a, δ_b)` with `l2NormVec δ_a ≤ r` and `l2NormVec δ_b ≤ r`,
every logit coordinate `c : ZMod p` shifts by at most
`(5 / 2) * p * (8 * √p * r + 4 * p * r^2)`. -/
theorem quadLogitsVec_fourier_perturb_le {p : ℕ} [NeZero p] (π : Equiv.Perm (ZMod p))
    (a b c : ZMod p) (δ_a δ_b : ZMod p → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hδa : l2NormVec δ_a ≤ r) (hδb : l2NormVec δ_b ≤ r) :
    |quadLogitsVec (fourierQuadMLP π) (fun i => oneHot a i + δ_a i)
        (fun i => oneHot b i + δ_b i) c -
      quadLogits (fourierQuadMLP π) (a, b) c| ≤
      (5 / 2 : ℝ) * (p : ℝ) * (4 * (2 * Real.sqrt (p : ℝ) * r) + (2 * Real.sqrt (p : ℝ) * r) ^ 2) := by
  have hdot : ∀ (w δ : ZMod p → ℝ), (∀ i, |w i| ≤ 1) →
      |∑ i : ZMod p, w i * δ i| ≤ Real.sqrt (p : ℝ) * l2NormVec δ := by
    intro w δ hw
    have hcs : (∑ i : ZMod p, w i * δ i) ^ 2 ≤
        (∑ i : ZMod p, (w i) ^ 2) * (∑ i : ZMod p, (δ i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w δ
    have hw_sq : ∑ i : ZMod p, (w i) ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ i : ZMod p, (w i) ^ 2
            ≤ ∑ _i : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (w i) ^ 2 = |w i| ^ 2 := (sq_abs (w i)).symm
              rw [h1]
              nlinarith [hw i, abs_nonneg (w i)]
        _ = (p : ℝ) := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hδ_nn : 0 ≤ ∑ i : ZMod p, (δ i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (δ i)
    have hsq : (∑ i : ZMod p, w i * δ i) ^ 2 ≤ (p : ℝ) * l2NormSqVec δ :=
      hcs.trans (mul_le_mul_of_nonneg_right hw_sq hδ_nn)
    calc
      |∑ i : ZMod p, w i * δ i|
          = Real.sqrt ((∑ i : ZMod p, w i * δ i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((p : ℝ) * l2NormSqVec δ) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (p : ℝ) * l2NormVec δ := by
            unfold l2NormVec
            exact Real.sqrt_mul (Nat.cast_nonneg p) _
  let θ := fourierQuadMLP π
  let dpre : ℝ := 2 * Real.sqrt (p : ℝ) * r
  have hdpre_nn : 0 ≤ dpre := by positivity
  have hhid_diff : ∀ j : Fin (4 * p),
      |quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
        quadHidden θ (a, b) j| ≤ 4 * dpre + dpre ^ 2 := by
    intro j
    let u : ℝ := θ.W1 j a + θ.W2 j b
    let Δ : ℝ := (∑ i : ZMod p, θ.W1 j i * δ_a i) + (∑ i : ZMod p, θ.W2 j i * δ_b i)
    have hpre_eq :
        (∑ i : ZMod p, θ.W1 j i * (oneHot a i + δ_a i)) +
          (∑ i : ZMod p, θ.W2 j i * (oneHot b i + δ_b i)) = u + Δ := by
      have h1 : (∑ i : ZMod p, θ.W1 j i * (oneHot a i + δ_a i)) =
          θ.W1 j a + ∑ i : ZMod p, θ.W1 j i * δ_a i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        unfold oneHot
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ i : ZMod p, θ.W2 j i * (oneHot b i + δ_b i)) =
          θ.W2 j b + ∑ i : ZMod p, θ.W2 j i * δ_b i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        unfold oneHot
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2]
      dsimp only [u, Δ]
      ring
    have hu_abs : |u| ≤ 2 := by
      calc
        |u| ≤ |θ.W1 j a| + |θ.W2 j b| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (fourierQuadMLP_W1_abs_le_one π j a)
            (fourierQuadMLP_W2_abs_le_one π j b)
        _ = 2 := by norm_num
    have hΔ_abs : |Δ| ≤ dpre := by
      calc
        |Δ| ≤ |∑ i : ZMod p, θ.W1 j i * δ_a i| + |∑ i : ZMod p, θ.W2 j i * δ_b i| :=
              abs_add_le _ _
        _ ≤ Real.sqrt (p : ℝ) * l2NormVec δ_a + Real.sqrt (p : ℝ) * l2NormVec δ_b :=
              add_le_add
                (hdot (θ.W1 j) δ_a (fourierQuadMLP_W1_abs_le_one π j))
                (hdot (θ.W2 j) δ_b (fourierQuadMLP_W2_abs_le_one π j))
        _ ≤ Real.sqrt (p : ℝ) * r + Real.sqrt (p : ℝ) * r :=
              add_le_add (mul_le_mul_of_nonneg_left hδa (Real.sqrt_nonneg _))
                (mul_le_mul_of_nonneg_left hδb (Real.sqrt_nonneg _))
        _ = dpre := by dsimp only [dpre]; ring
    unfold quadHiddenVec quadHidden
    rw [hpre_eq]
    have hsq_sub : (u + Δ) ^ 2 - u ^ 2 = 2 * u * Δ + Δ ^ 2 := by ring
    change |(u + Δ) ^ 2 - u ^ 2| ≤ 4 * dpre + dpre ^ 2
    rw [hsq_sub]
    calc
      |2 * u * Δ + Δ ^ 2|
          ≤ |2 * u * Δ| + |Δ ^ 2| := abs_add_le _ _
      _ = 2 * |u| * |Δ| + |Δ| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      _ ≤ 2 * 2 * dpre + dpre ^ 2 := by
            have h1 : 2 * |u| * |Δ| ≤ 2 * 2 * dpre := by nlinarith [abs_nonneg u, abs_nonneg Δ]
            have h2 : |Δ| ^ 2 ≤ dpre ^ 2 := by nlinarith [abs_nonneg Δ]
            linarith
      _ = 4 * dpre + dpre ^ 2 := by ring
  unfold quadLogitsVec quadLogits
  rw [← Finset.sum_sub_distrib]
  have hre :
      ∑ j : Fin (4 * p),
        (θ.U c j * quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
          θ.U c j * quadHidden θ (a, b) j) =
      ∑ j : Fin (4 * p),
        θ.U c j * (quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
          quadHidden θ (a, b) j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hre]
  calc
    |∑ j : Fin (4 * p),
        θ.U c j * (quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
          quadHidden θ (a, b) j)|
        ≤ ∑ j : Fin (4 * p),
            |θ.U c j * (quadHiddenVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) j -
              quadHidden θ (a, b) j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (4 * p), |θ.U c j| * (4 * dpre + dpre ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hhid_diff j) (abs_nonneg _)
    _ = (∑ j : Fin (4 * p), |θ.U c j|) * (4 * dpre + dpre ^ 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((5 / 2 : ℝ) * (p : ℝ)) * (4 * dpre + dpre ^ 2) :=
          mul_le_mul_of_nonneg_right (fourierQuadMLP_U_l1_le π c) (by positivity)

/-- **Theorem 4A (`ℓ_2` Certified Adversarial Robustness Radius for Task 1):**
for every `p ≥ 1`, every token permutation `π : Equiv.Perm (ZMod p)`, every clean input `(a, b)`,
and every additive perturbation `(δ_a, δ_b)` inside the `ℓ_2` ball of radius `1 / (50 * √p)`,
`fourierQuadMLP π` strictly classifies `relabelTarget π (a, b)` with zero adversarial error
(retaining strict margin `> 0` on every competing class `c ≠ relabelTarget π (a, b)`). -/
theorem fourier_circuit_certified_robust_radius_task1 {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) (δ_a δ_b : ZMod p → ℝ)
    (hδa : l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (p : ℝ)))
    (hδb : l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (p : ℝ))) :
    (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) c <
        quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) (relabelTarget π (a, b))) ∧
    strictZeroOneLoss
      (quadLogitsVec (fourierQuadMLP π)
        (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
      (relabelTarget π (a, b)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  have hr_nn : 0 ≤ 1 / (50 * Real.sqrt (p : ℝ)) := by positivity
  have hdpre_eq : 2 * Real.sqrt (p : ℝ) * (1 / (50 * Real.sqrt (p : ℝ))) = 1 / 25 := by
    field_simp [hsqrt_ne]
    norm_num
  have hshift_lt : ∀ c : ZMod p,
      |quadLogitsVec (fourierQuadMLP π) (fun i => oneHot a i + δ_a i)
          (fun i => oneHot b i + δ_b i) c -
        quadLogits (fourierQuadMLP π) (a, b) c| < (p : ℝ) / 2 := by
    intro c
    have hpert := quadLogitsVec_fourier_perturb_le π a b c δ_a δ_b hr_nn hδa hδb
    rw [hdpre_eq] at hpert
    nlinarith
  have hstrict : ∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
      quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) c <
        quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) (relabelTarget π (a, b)) := by
    intro c hc
    have hc_clean : quadLogits (fourierQuadMLP π) (a, b) c = 0 :=
      (quadMLP_exact_relabelTarget π a b).2.1 c hc
    have hy_clean : quadLogits (fourierQuadMLP π) (a, b) (relabelTarget π (a, b)) = (p : ℝ) :=
      (quadMLP_exact_relabelTarget π a b).1
    have h1 := (abs_lt.mp (hshift_lt c)).2
    have h2 := (abs_lt.mp (hshift_lt (relabelTarget π (a, b)))).1
    rw [hc_clean] at h1
    rw [hy_clean] at h2
    linarith
  refine ⟨hstrict, ?_⟩
  unfold strictZeroOneLoss
  exact ite_eq_left hstrict

/-- **`ℓ_∞` Certified Adversarial Robustness Corollary for Task 1:**
every perturbation with `∀ i, |δ_a i| ≤ 1 / (50 * p)` and `∀ i, |δ_b i| ≤ 1 / (50 * p)` lies
inside the `ℓ_2` certified ball `1 / (50 * √p)` and incurs zero adversarial error. -/
theorem fourier_circuit_certified_robust_linf_task1 {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) (δ_a δ_b : ZMod p → ℝ)
    (hδa : ∀ i : ZMod p, |δ_a i| ≤ 1 / (50 * (p : ℝ)))
    (hδb : ∀ i : ZMod p, |δ_b i| ≤ 1 / (50 * (p : ℝ))) :
    strictZeroOneLoss
      (quadLogitsVec (fourierQuadMLP π)
        (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
      (relabelTarget π (a, b)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
  have hl2_of_linf : ∀ δ : ZMod p → ℝ, (∀ i, |δ i| ≤ 1 / (50 * (p : ℝ))) →
      l2NormVec δ ≤ 1 / (50 * Real.sqrt (p : ℝ)) := by
    intro δ hδ
    unfold l2NormVec l2NormSqVec
    have hsq : ∑ i : ZMod p, (δ i) ^ 2 ≤ (1 / (50 * Real.sqrt (p : ℝ))) ^ 2 := by
      calc
        ∑ i : ZMod p, (δ i) ^ 2
            ≤ ∑ _i : ZMod p, (1 / (50 * (p : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs (δ i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
        _ = (p : ℝ) * (1 / (50 * (p : ℝ))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ = (1 / (50 * Real.sqrt (p : ℝ))) ^ 2 := by
              rw [div_pow, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]
              field_simp [ne_of_gt hp_pos]
    calc
      Real.sqrt (∑ i : ZMod p, (δ i) ^ 2)
          ≤ Real.sqrt ((1 / (50 * Real.sqrt (p : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / (50 * Real.sqrt (p : ℝ)) := Real.sqrt_sq (by positivity)
  exact (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b
    (hl2_of_linf δ_a hδa) (hl2_of_linf δ_b hδb)).2

/-- Exact `ℓ_1` row-sum bound on the sparse Stage-2 folding matrix `foldModMatrix`:
every row `y : ZMod q` has at most `p / q + 1` ones (the exact fiber cardinality upper bound). -/
theorem foldModMatrix_row_l1_le {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (y : ZMod q) :
    ∑ s : ZMod p, |foldModMatrix p q π_in π_out y s| ≤ ((p / q + 1 : ℕ) : ℝ) := by
  have hpt : ∀ s : ZMod p,
      |foldModMatrix p q π_in π_out y s| =
        if ModArithArchitectures.foldMod p q (π_in.symm s) = π_out.symm y then (1 : ℝ) else 0 := by
    intro s
    unfold foldModMatrix
    have hiff : y = π_out (ModArithArchitectures.foldMod p q (π_in.symm s)) ↔
        ModArithArchitectures.foldMod p q (π_in.symm s) = π_out.symm y := by
      constructor
      · intro h; rw [h, π_out.symm_apply_apply]
      · intro h; rw [h, π_out.apply_symm_apply]
    by_cases h : y = π_out (ModArithArchitectures.foldMod p q (π_in.symm s))
    · have h2 : ModArithArchitectures.foldMod p q (π_in.symm s) = π_out.symm y := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h2, abs_one]
    · have hnot : ModArithArchitectures.foldMod p q (π_in.symm s) ≠ π_out.symm y :=
        fun h' => h (hiff.mpr h')
      rw [ite_eq_right h, ite_eq_right hnot, abs_zero]
  simp_rw [hpt]
  rw [Equiv.sum_comp π_in.symm
    (fun s : ZMod p => if ModArithArchitectures.foldMod p q s = π_out.symm y then (1 : ℝ) else 0)]
  have hsum_card :
      (∑ s : ZMod p, if ModArithArchitectures.foldMod p q s = π_out.symm y then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun s : ZMod p =>
          Assumptions.Instances.FoldedModularAddition.foldMod p q s = π_out.symm y)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (if Assumptions.Instances.FoldedModularAddition.foldMod p q s = π_out.symm y then (1 : ℝ) else 0) = _
    split_ifs <;> simp
  rw [hsum_card, card_foldMod_fiber p q (π_out.symm y)]
  have hnat : p / q + (if (π_out.symm y).val < p % q then 1 else 0) ≤ p / q + 1 := by
    split_ifs <;> omega
  exact_mod_cast hnat

/-- **Theorem 4B (`ℓ_2` Certified Adversarial Robustness Radius for Task 2):**
composing `fourierQuadMLP π_in` with the Stage-2 folding head `foldModHead p q π_in π_out` yields
an explicit certified `ℓ_2` robustness radius `1 / (50 * (p / q + 1) * √p)` on Task 2
(`relabelFoldTarget p q π_in π_out`), with strict 0% adversarial classification error across all
`p²` inputs. -/
theorem fourier_circuit_certified_robust_radius_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (a b : ZMod p) (δ_a δ_b : ZMod p → ℝ)
    (hδa : l2NormVec δ_a ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)))
    (hδb : l2NormVec δ_b ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) :
    (∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
      foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) y <
        foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelFoldTarget p q π_in π_out (a, b))) ∧
    strictZeroOneLoss
      (foldModHead p q π_in π_out
        (quadLogitsVec (fourierQuadMLP π_in)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
      (relabelFoldTarget p q π_in π_out (a, b)) = 0 := by
  let F : ℝ := ((p / q + 1 : ℕ) : ℝ)
  have hF_ge1 : 1 ≤ F := by
    dsimp only [F]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (p / q)))
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one hF_ge1
  have hF_ne : F ≠ 0 := ne_of_gt hF_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  let r : ℝ := 1 / (50 * F * Real.sqrt (p : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hdpre_eq : 2 * Real.sqrt (p : ℝ) * r = 1 / (25 * F) := by
    dsimp only [r]
    field_simp [hF_ne, hsqrt_ne]
    norm_num
  have hstage1_le : ∀ s : ZMod p,
      |quadLogitsVec (fourierQuadMLP π_in)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
        quadLogits (fourierQuadMLP π_in) (a, b) s| ≤
        (5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2) := by
    intro s
    have hpert := quadLogitsVec_fourier_perturb_le π_in a b s δ_a δ_b hr_nn hδa hδb
    rwa [hdpre_eq] at hpert
  have hstage2_lt : ∀ y : ZMod q,
      |foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) y -
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y| < (p : ℝ) / 2 := by
    intro y
    unfold foldModHead
    rw [← Finset.sum_sub_distrib]
    have hre :
        ∑ s : ZMod p,
          (foldModMatrix p q π_in π_out y s *
              quadLogitsVec (fourierQuadMLP π_in)
                (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
            foldModMatrix p q π_in π_out y s * quadLogits (fourierQuadMLP π_in) (a, b) s) =
        ∑ s : ZMod p,
          foldModMatrix p q π_in π_out y s *
            (quadLogitsVec (fourierQuadMLP π_in)
                (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
              quadLogits (fourierQuadMLP π_in) (a, b) s) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [hre]
    have hM_nn : 0 ≤ (5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2) := by
      positivity
    have hbound_y :
        |∑ s : ZMod p,
            foldModMatrix p q π_in π_out y s *
              (quadLogitsVec (fourierQuadMLP π_in)
                  (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
                quadLogits (fourierQuadMLP π_in) (a, b) s)| ≤
          F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) := by
      calc
        |∑ s : ZMod p,
            foldModMatrix p q π_in π_out y s *
              (quadLogitsVec (fourierQuadMLP π_in)
                  (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
                quadLogits (fourierQuadMLP π_in) (a, b) s)|
            ≤ ∑ s : ZMod p,
                |foldModMatrix p q π_in π_out y s *
                  (quadLogitsVec (fourierQuadMLP π_in)
                      (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i) s -
                    quadLogits (fourierQuadMLP π_in) (a, b) s)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : ZMod p, |foldModMatrix p q π_in π_out y s| *
              ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hstage1_le s) (abs_nonneg _)
        _ = (∑ s : ZMod p, |foldModMatrix p q π_in π_out y s|) *
              ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) :=
              mul_le_mul_of_nonneg_right (foldModMatrix_row_l1_le π_in π_out y) hM_nn
    have hcoeff_lt :
        F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) < (p : ℝ) / 2 := by
      have hsimp :
          F * ((5 / 2 : ℝ) * (p : ℝ) * (4 * (1 / (25 * F)) + (1 / (25 * F)) ^ 2)) =
            (p : ℝ) * (2 / 5 + 1 / (250 * F)) := by
        field_simp [hF_ne]
        ring
      rw [hsimp]
      have hfrac : 1 / (250 * F) ≤ 1 / 250 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    exact lt_of_le_of_lt hbound_y hcoeff_lt
  have hstrict : ∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
      foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) y <
        foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelFoldTarget p q π_in π_out (a, b)) := by
    intro y hy
    have hy_clean :
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b)) y = 0 := by
      rw [quadMLP_foldMod_exact]; simp [hy]
    have ht_clean :
        foldModHead p q π_in π_out (quadLogits (fourierQuadMLP π_in) (a, b))
          (relabelFoldTarget p q π_in π_out (a, b)) = (p : ℝ) := by
      rw [quadMLP_foldMod_exact]; simp
    have h1 := (abs_lt.mp (hstage2_lt y)).2
    have h2 := (abs_lt.mp (hstage2_lt (relabelFoldTarget p q π_in π_out (a, b)))).1
    rw [hy_clean] at h1
    rw [ht_clean] at h2
    linarith
  refine ⟨hstrict, ?_⟩
  unfold strictZeroOneLoss
  exact ite_eq_left hstrict

/-- **Theorem 4C.1 (Universal Adversarial Attack Bound at Distance `√2` for Task 1):**
for EVERY classifier `g` that is accurate on all clean one-hot inputs of Task 1 (`p ≥ 2`) and
EVERY input `(a, b)`, there exists an explicit perturbation `(δ_a, δ_b)` with exact `ℓ_2` norm
`l2NormVec δ_a = Real.sqrt 2`, `l2NormVec δ_b = 0`, and `ℓ_∞` norm `≤ 1` that forces strict
misclassification (`strictZeroOneLoss = 1`, i.e., 100% adversarial attack success rate). -/
theorem adversarial_attack_succeeds_at_distance_sqrt2_task1 {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p))
    (g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ))
    (hclean : ∀ a b : ZMod p,
      strictZeroOneLoss (g (oneHot a) (oneHot b)) (relabelTarget π (a, b)) = 0)
    (a b : ZMod p) :
    ∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧
      l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (g (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 1 := by
  let a' : ZMod p := a + 1
  have ha_ne : a' ≠ a := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by
      have h' : a + 1 = a + 0 := by simpa [a'] using h
      exact add_left_cancel h'
    have hval := congrArg ZMod.val h10
    have h1val : ((1 : ℕ) : ZMod p).val = 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero] at hval
    simp only [Nat.cast_one] at h1val
    omega
  let δ_a : ZMod p → ℝ := fun i => oneHot a' i - oneHot a i
  let δ_b : ZMod p → ℝ := fun _ => 0
  refine ⟨δ_a, δ_b, ?_, ?_, ?_, ?_⟩
  · unfold l2NormVec l2NormSqVec
    change Real.sqrt (∑ i : ZMod p, (oneHot a' i - oneHot a i) ^ 2) = Real.sqrt 2
    rw [oneHot_l2Sq_dist ha_ne]
  · unfold l2NormVec l2NormSqVec
    simp [δ_b]
  · intro i
    refine ⟨?_, by simp [δ_b]⟩
    dsimp only [δ_a]
    unfold oneHot
    by_cases h1 : i = a' <;> by_cases h2 : i = a <;> simp [h1, h2, ha_ne, Ne.symm ha_ne]
  · have hadd_a : (fun i => oneHot a i + δ_a i) = oneHot a' := by
      funext i; dsimp only [δ_a]; ring
    have hadd_b : (fun i => oneHot b i + δ_b i) = oneHot b := by
      funext i; dsimp only [δ_b]; ring
    rw [hadd_a, hadd_b]
    have htarget_ne : relabelTarget π (a', b) ≠ relabelTarget π (a, b) :=
      fun heq => ha_ne (relabelTarget_right_cancel π a' a b heq)
    have hclean' := hclean a' b
    unfold strictZeroOneLoss at hclean' ⊢
    have hall' : ∀ c : ZMod p, c ≠ relabelTarget π (a', b) →
        g (oneHot a') (oneHot b) c < g (oneHot a') (oneHot b) (relabelTarget π (a', b)) := by
      by_contra hnot
      simp [hnot] at hclean'
    have hlt := hall' (relabelTarget π (a, b)) (Ne.symm htarget_ne)
    have hnot : ¬ (∀ c : ZMod p, c ≠ relabelTarget π (a, b) →
        g (oneHot a') (oneHot b) c < g (oneHot a') (oneHot b) (relabelTarget π (a, b))) := by
      intro hall
      have hlt2 := hall (relabelTarget π (a', b)) htarget_ne
      linarith
    simp [hnot]

/-- **Theorem 4C.2 (Universal Adversarial Attack Bound at Distance `√2` for Task 2):**
for EVERY classifier `g` that is accurate on all clean one-hot inputs of Task 2 (`2 ≤ q ≤ p`, in
particular `2 ≤ q < p`) and EVERY input `(a, b)`, there exists an explicit perturbation `(δ_a, δ_b)`
with exact `ℓ_2` norm `l2NormVec δ_a = Real.sqrt 2`, `l2NormVec δ_b = 0`, and `ℓ_∞` norm `≤ 1`
that forces strict misclassification (`strictZeroOneLoss = 1`, 100% adversarial attack success rate). -/
theorem adversarial_attack_succeeds_at_distance_sqrt2_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (hq : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod q → ℝ))
    (hclean : ∀ a b : ZMod p,
      strictZeroOneLoss (g (oneHot a) (oneHot b))
        (relabelFoldTarget p q π_in π_out (a, b)) = 0)
    (a b : ZMod p) :
    ∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧
      l2NormVec δ_b = 0 ∧
      (∀ i : ZMod p, |δ_a i| ≤ 1 ∧ |δ_b i| ≤ 1) ∧
      strictZeroOneLoss
        (g (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelFoldTarget p q π_in π_out (a, b)) = 1 := by
  let s : ZMod p := π_in.symm a + π_in.symm b
  let s' : ZMod p := if ModArithArchitectures.foldMod p q s = 0 then (1 : ZMod p) else 0
  have hfold_ne : ModArithArchitectures.foldMod p q s' ≠ ModArithArchitectures.foldMod p q s := by
    by_cases hs0 : ModArithArchitectures.foldMod p q s = 0
    · simp only [s', hs0, ↓reduceIte]
      unfold ModArithArchitectures.foldMod
      have h1p : (1 : ZMod p).val = 1 := by
        have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1p]
      intro h10
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
      omega
    · simp only [s', hs0, ↓reduceIte]
      unfold ModArithArchitectures.foldMod
      rw [ZMod.val_zero, Nat.cast_zero]
      exact Ne.symm hs0
  let a' : ZMod p := π_in (s' - π_in.symm b)
  have hsum' : π_in.symm a' + π_in.symm b = s' := by
    dsimp only [a']
    rw [π_in.symm_apply_apply, sub_add_cancel]
  have htarget_ne :
      relabelFoldTarget p q π_in π_out (a', b) ≠ relabelFoldTarget p q π_in π_out (a, b) := by
    rw [relabelFoldTarget_eq, relabelFoldTarget_eq, hsum']
    intro heq
    exact hfold_ne (π_out.injective heq)
  have ha_ne : a' ≠ a := fun h => htarget_ne (by rw [h])
  let δ_a : ZMod p → ℝ := fun i => oneHot a' i - oneHot a i
  let δ_b : ZMod p → ℝ := fun _ => 0
  refine ⟨δ_a, δ_b, ?_, ?_, ?_, ?_⟩
  · unfold l2NormVec l2NormSqVec
    change Real.sqrt (∑ i : ZMod p, (oneHot a' i - oneHot a i) ^ 2) = Real.sqrt 2
    rw [oneHot_l2Sq_dist ha_ne]
  · unfold l2NormVec l2NormSqVec
    simp [δ_b]
  · intro i
    refine ⟨?_, by simp [δ_b]⟩
    dsimp only [δ_a]
    unfold oneHot
    by_cases h1 : i = a' <;> by_cases h2 : i = a <;> simp [h1, h2, ha_ne, Ne.symm ha_ne]
  · have hadd_a : (fun i => oneHot a i + δ_a i) = oneHot a' := by
      funext i; dsimp only [δ_a]; ring
    have hadd_b : (fun i => oneHot b i + δ_b i) = oneHot b := by
      funext i; dsimp only [δ_b]; ring
    rw [hadd_a, hadd_b]
    have hclean' := hclean a' b
    unfold strictZeroOneLoss at hclean' ⊢
    have hall' : ∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a', b) →
        g (oneHot a') (oneHot b) y <
          g (oneHot a') (oneHot b) (relabelFoldTarget p q π_in π_out (a', b)) := by
      by_contra hnot
      simp [hnot] at hclean'
    have hlt := hall' (relabelFoldTarget p q π_in π_out (a, b)) (Ne.symm htarget_ne)
    have hnot : ¬ (∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a, b) →
        g (oneHot a') (oneHot b) y <
          g (oneHot a') (oneHot b) (relabelFoldTarget p q π_in π_out (a, b))) := by
      intro hall
      have hlt2 := hall (relabelFoldTarget p q π_in π_out (a', b)) htarget_ne
      linarith
    simp [hnot]

/-- **Open-Gap Certified Adversarial Robustness Bracket `[1 / (50 √p), √2]` for Task 1:**
for every `p ≥ 2` and every `π : Equiv.Perm (ZMod p)`, `fourierQuadMLP π` achieves 0% adversarial
error everywhere inside `‖δ_a‖₂, ‖δ_b‖₂ ≤ 1 / (50 √p)`, while at `‖δ_a‖₂ = √2` adversarial attack
succeeds on 100% of inputs (establishing an open-gap certified bracket with an open `O(√p)` gap
between the certified radius and the `√2` attack). -/
theorem fourier_circuit_robustness_bracket_task1 {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π (a, b)) = 1) := by
  refine ⟨fun δ_a δ_b hδa hδb =>
    (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b hδa hδb).2, ?_⟩
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b'))
        (relabelTarget π (a', b')) = 0 := by
    intro a' b'
    unfold strictZeroOneLoss
    have hstrict : ∀ c : ZMod p, c ≠ relabelTarget π (a', b') →
        quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b') c <
          quadLogitsVec (fourierQuadMLP π) (oneHot a') (oneHot b') (relabelTarget π (a', b')) := by
      intro c hc
      rw [quadLogitsVec_oneHot_eq, quadLogitsVec_oneHot_eq]
      exact (quadMLP_exact_relabelTarget π a' b').2.2 c hc
    exact ite_eq_left hstrict
  obtain ⟨δ_a, δ_b, h1, h2, _, h4⟩ :=
    adversarial_attack_succeeds_at_distance_sqrt2_task1 hp π
      (quadLogitsVec (fourierQuadMLP π)) hclean a b
  exact ⟨δ_a, δ_b, h1, h2, h4⟩

/-- **Open-Gap Certified Adversarial Robustness Bracket `[1 / (50 (p/q + 1) √p), √2]` for Task 2:**
for every `2 ≤ q ≤ p` and `(π_in, π_out)`, `foldModHead ∘ fourierQuadMLP π_in` achieves 0%
adversarial error everywhere inside `‖δ_a‖₂, ‖δ_b‖₂ ≤ 1 / (50 * (p / q + 1) * √p)`, while at
`‖δ_a‖₂ = √2` adversarial attack succeeds on 100% of inputs (establishing an open-gap certified
bracket with an open `O((p / q + 1) √p)` / `O(p^{3/2} / q)` gap between the certified radius and
the `√2` attack). -/
theorem fourier_circuit_robustness_bracket_task2 {p q : ℕ} [NeZero p] [NeZero q]
    (hq : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    (∀ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      l2NormVec δ_b ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) →
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 0) ∧
    (∃ δ_a δ_b : ZMod p → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      strictZeroOneLoss
        (foldModHead p q π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget p q π_in π_out (a, b)) = 1) := by
  refine ⟨fun δ_a δ_b hδa hδb =>
    (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b hδa hδb).2, ?_⟩
  let g : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod q → ℝ) :=
    fun x y => foldModHead p q π_in π_out (quadLogitsVec (fourierQuadMLP π_in) x y)
  have hclean : ∀ a' b' : ZMod p,
      strictZeroOneLoss (g (oneHot a') (oneHot b'))
        (relabelFoldTarget p q π_in π_out (a', b')) = 0 := by
    intro a' b'
    unfold strictZeroOneLoss
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hstrict : ∀ y : ZMod q, y ≠ relabelFoldTarget p q π_in π_out (a', b') →
        g (oneHot a') (oneHot b') y <
          g (oneHot a') (oneHot b') (relabelFoldTarget p q π_in π_out (a', b')) := by
      intro y hy
      dsimp only [g]
      have hvec : quadLogitsVec (fourierQuadMLP π_in) (oneHot a') (oneHot b') =
          quadLogits (fourierQuadMLP π_in) (a', b') := by
        funext s; exact quadLogitsVec_oneHot_eq (fourierQuadMLP π_in) a' b' s
      rw [hvec, quadMLP_foldMod_exact, quadMLP_foldMod_exact]
      simp [hy, hp_pos]
    exact ite_eq_left hstrict
  obtain ⟨δ_a, δ_b, h1, h2, _, h4⟩ :=
    adversarial_attack_succeeds_at_distance_sqrt2_task2 hq hqp π_in π_out g hclean a b
  exact ⟨δ_a, δ_b, h1, h2, h4⟩

end AdversarialRobustness

end OpenTheory.Instances.ModArith.Robustness
