import Assumptions.Instances.ModArith
import Objects.Derived
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Problems.Taxonomy
import Theorems.Generalization.SurrogateCalibration
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Modular-Addition Softmax Alignment & Certified Adversarial Perturbation Robustness

Grounded onto the Stage 2/3 spine (`Assumptions.Instances.ModArith`, `Objects.Derived`
`ThreatModel` / `advEnnRisk` / `certifiedRadius` / `embeddedCertifiedRadius`,
`Theorems.Generalization.SurrogateCalibration`, `Theorems.Instances.ModArith.Architectures`,
and `Problems.TheoremFamily`):

1. Exact agreement `softmaxCELoss_eq_relabelModAdd` between general `SurrogateCalibration.softmaxCELoss`
   and `RelabelledModAddNeural.softmaxCrossEntropyLoss` on `ZMod p`.
2. Certified `ℓ₂` and `ℓ_∞` perturbation robustness radii and sharp `√2` adversarial attacks for
   Task 1 (`fourierQuadMLP`) and Task 2 (`foldModHead ∘ fourierQuadMLP`), establishing the
   open-gap certified brackets `[1 / (50 √p), √2]` and `[1 / (50 (p/q + 1) √p), √2]`.
3. Direct grounding onto `Objects.Derived.embeddedCertifiedRadius`, `ThreatModel.ball`, and
   `advEnnRisk` on `EuclideanSpace ℝ (ZMod p) × EuclideanSpace ℝ (ZMod p)`, plus
   `Problems.TheoremFamily` and kernel-checked `Problems.Dominates` exports.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Objects
open OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddNeural
open OpenTheory.Theorems.Instances.ModArith.Architectures
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Robustness

/-- Exact agreement with `RelabelledModAddNeural.softmaxCrossEntropyLoss` on `ZMod p`. -/
theorem softmaxCELoss_eq_relabelModAdd {p : ℕ} [NeZero p] (z : ZMod p → ℝ) (y : ZMod p) :
    softmaxCELoss z y = RelabelledModAddNeural.softmaxCrossEntropyLoss z y := by
  unfold softmaxCELoss RelabelledModAddNeural.softmaxCrossEntropyLoss
  rfl

/-! ## Private Arithmetic Helpers (Zero Cross-Worker Dependencies) -/

private theorem relabelTarget_right_cancel_local {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) (a b c : ZMod p)
    (h : relabelTarget π (a, c) = relabelTarget π (b, c)) : a = b := by
  have h1 : π.symm a + π.symm c = π.symm b + π.symm c := π.injective h
  exact π.symm.injective (add_right_cancel h1)

private theorem card_foldMod_fiber_local (p q : ℕ) [NeZero p] [NeZero q] (y : ZMod q) :
    (Finset.univ.filter (fun s : ZMod p => foldMod p q s = y)).card =
      p / q + if y.val < p % q then 1 else 0 := by
  have hqpos : 0 < q := NeZero.pos q
  have hy_lt : y.val < q := ZMod.val_lt y
  have hdivmod : q * (p / q) + p % q = p := Nat.div_add_mod p q
  let k : ℕ := p / q + if y.val < p % q then 1 else 0
  have hbound : ∀ j : Fin k, j.val * q + y.val < p := by
    intro j
    by_cases hlt : y.val < p % q
    · have hj : j.val < p / q + 1 := by simpa [k, hlt] using j.isLt
      by_cases heq : j.val = p / q
      · rw [heq]; nlinarith
      · have hj' : j.val + 1 ≤ p / q := by omega
        have hmul : (j.val + 1) * q ≤ (p / q) * q := Nat.mul_le_mul_right q hj'
        have hmul' : j.val * q + q ≤ q * (p / q) := by linarith
        omega
    · have hj : j.val < p / q := by simpa [k, hlt] using j.isLt
      have hj' : j.val + 1 ≤ p / q := by omega
      have hmul : (j.val + 1) * q ≤ (p / q) * q := Nat.mul_le_mul_right q hj'
      have hmul' : j.val * q + q ≤ q * (p / q) := by linarith
      omega
  have hcard_k : (Finset.univ : Finset (Fin k)).card = k := by
    rw [Finset.card_univ, Fintype.card_fin]
  change (Finset.univ.filter (fun s : ZMod p => foldMod p q s = y)).card = k
  rw [← hcard_k]
  symm
  refine Finset.card_bij (fun (j : Fin k) _ => ((j.val * q + y.val : ℕ) : ZMod p)) ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold foldMod
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hbound j)]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  · intro j₁ _ j₂ _ heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hbound j₁), Nat.mod_eq_of_lt (hbound j₂)] at hval
    have hmul : j₁.val * q = j₂.val * q := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqpos hmul)
  · intro s hs
    rw [Finset.mem_filter] at hs
    have hmod : s.val % q = y.val := by
      have h1 := congrArg ZMod.val hs.2
      unfold foldMod at h1
      rwa [ZMod.val_natCast] at h1
    have hs_decomp : (s.val / q) * q + y.val = s.val := by
      rw [← hmod, mul_comm]
      exact Nat.div_add_mod s.val q
    have hs_lt : s.val < p := ZMod.val_lt s
    have hjk : s.val / q < k := by
      by_cases hlt : y.val < p % q
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have h1 : p / q + 1 ≤ s.val / q := by omega
        have h2 : p % q < q := Nat.mod_lt p hqpos
        have hmul : (p / q + 1) * q ≤ (s.val / q) * q := Nat.mul_le_mul_right q h1
        linarith
      · simp only [k, hlt, ↓reduceIte]
        by_contra hge
        have h1 : p / q ≤ s.val / q := by omega
        have hmul : (p / q) * q ≤ (s.val / q) * q := Nat.mul_le_mul_right q h1
        linarith
    refine ⟨⟨s.val / q, hjk⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    rw [hs_decomp, ZMod.natCast_zmod_val]

/-! ## Section 1: Adversarial Perturbation Robustness (`ℓ₂` / `ℓ_∞` Certified Radius & `√2` Attack) -/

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
`Architectures.quadLogits`. -/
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
  have hdot : ∀ (u δ : ZMod p → ℝ), (∀ i, |u i| ≤ 1) →
      |∑ i : ZMod p, u i * δ i| ≤ Real.sqrt (p : ℝ) * l2NormVec δ := by
    intro u δ hu
    have hcs : (∑ i : ZMod p, u i * δ i) ^ 2 ≤
        (∑ i : ZMod p, (u i) ^ 2) * (∑ i : ZMod p, (δ i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u δ
    have hu_sq : ∑ i : ZMod p, (u i) ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ i : ZMod p, (u i) ^ 2
            ≤ ∑ _i : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : (u i) ^ 2 = |u i| ^ 2 := (sq_abs (u i)).symm
              rw [h1]
              nlinarith [hu i, abs_nonneg (u i)]
        _ = (p : ℝ) := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hδ_nn : 0 ≤ ∑ i : ZMod p, (δ i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (δ i)
    have hsq : (∑ i : ZMod p, u i * δ i) ^ 2 ≤ (p : ℝ) * l2NormSqVec δ :=
      hcs.trans (mul_le_mul_of_nonneg_right hu_sq hδ_nn)
    calc
      |∑ i : ZMod p, u i * δ i|
          = Real.sqrt ((∑ i : ZMod p, u i * δ i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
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

/-- **`ℓ_2` Certified Adversarial Robustness Radius for Task 1:**
for every `p ≥ 1`, every token permutation `π : Equiv.Perm (ZMod p)`, every clean input `(a, b)`,
and every additive perturbation `(δ_a, δ_b)` inside the `ℓ_2` ball of radius `1 / (50 * √p)`,
`fourierQuadMLP π` strictly classifies `relabelTarget π (a, b)` with zero adversarial error. -/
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
        if foldMod p q (π_in.symm s) = π_out.symm y then (1 : ℝ) else 0 := by
    intro s
    unfold foldModMatrix
    have hiff : y = π_out (foldMod p q (π_in.symm s)) ↔
        foldMod p q (π_in.symm s) = π_out.symm y := by
      constructor
      · intro h; rw [h, π_out.symm_apply_apply]
      · intro h; rw [h, π_out.apply_symm_apply]
    by_cases h : y = π_out (foldMod p q (π_in.symm s))
    · have h2 : foldMod p q (π_in.symm s) = π_out.symm y := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h2, abs_one]
    · have hnot : foldMod p q (π_in.symm s) ≠ π_out.symm y :=
        fun h' => h (hiff.mpr h')
      rw [ite_eq_right h, ite_eq_right hnot, abs_zero]
  simp_rw [hpt]
  rw [Equiv.sum_comp π_in.symm
    (fun s : ZMod p => if foldMod p q s = π_out.symm y then (1 : ℝ) else 0)]
  have hsum_card :
      (∑ s : ZMod p, if foldMod p q s = π_out.symm y then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun s : ZMod p =>
          foldMod p q s = π_out.symm y)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [hsum_card, card_foldMod_fiber_local p q (π_out.symm y)]
  have hnat : p / q + (if (π_out.symm y).val < p % q then 1 else 0) ≤ p / q + 1 := by
    split_ifs <;> omega
  exact_mod_cast hnat

/-- **`ℓ_2` Certified Adversarial Robustness Radius for Task 2:**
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

/-- **Universal Adversarial Attack Bound at Distance `√2` for Task 1:**
for EVERY classifier `g` that is accurate on all clean one-hot inputs of Task 1 (`p ≥ 2`) and
EVERY input `(a, b)`, there exists an explicit perturbation `(δ_a, δ_b)` with exact `ℓ_2` norm
`l2NormVec δ_a = Real.sqrt 2`, `l2NormVec δ_b = 0`, and `ℓ_∞` norm `≤ 1` that forces strict
misclassification (`strictZeroOneLoss = 1`). -/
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
      fun heq => ha_ne (relabelTarget_right_cancel_local π a' a b heq)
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

/-- **Universal Adversarial Attack Bound at Distance `√2` for Task 2:**
for EVERY classifier `g` that is accurate on all clean one-hot inputs of Task 2 (`2 ≤ q ≤ p`) and
EVERY input `(a, b)`, there exists an explicit perturbation `(δ_a, δ_b)` with exact `ℓ_2` norm
`l2NormVec δ_a = Real.sqrt 2`, `l2NormVec δ_b = 0`, and `ℓ_∞` norm `≤ 1` that forces strict
misclassification (`strictZeroOneLoss = 1`). -/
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
  let s' : ZMod p := if foldMod p q s = 0 then (1 : ZMod p) else 0
  have hfold_ne : foldMod p q s' ≠ foldMod p q s := by
    by_cases hs0 : foldMod p q s = 0
    · simp only [s', hs0, ↓reduceIte]
      unfold foldMod
      have h1p : (1 : ZMod p).val = 1 := by
        have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1p]
      intro h10
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
      omega
    · simp only [s', hs0, ↓reduceIte]
      unfold foldMod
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

/-- **Open-Gap Certified Adversarial Robustness Bracket `[1 / (50 √p), √2]` for Task 1.** -/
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

/-- **Open-Gap Certified Adversarial Robustness Bracket `[1 / (50 (p/q + 1) √p), √2]` for Task 2.** -/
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

/-! ## Section 2: `Objects.Derived` (`ThreatModel`, `advEnnRisk`, `embeddedCertifiedRadius`) & `TheoremFamily` Grounding -/

section SpineGrounding

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Product Euclidean embedding space `E_p := EuclideanSpace ℝ (ZMod p) × EuclideanSpace ℝ (ZMod p)`
(whose product metric is `max (‖x' - x‖₂) (‖y' - y‖₂)`). -/
abbrev OneHotEuclidPair (p : ℕ) [NeZero p] : Type :=
  EuclideanSpace ℝ (ZMod p) × EuclideanSpace ℝ (ZMod p)

/-- Canonical embedding of discrete token pairs `(a, b) : ZMod p × ZMod p` into
`OneHotEuclidPair p`. -/
def oneHotPairEuclid (x : ZMod p × ZMod p) : OneHotEuclidPair p :=
  (WithLp.toLp 2 (oneHot x.1), WithLp.toLp 2 (oneHot x.2))

/-- Continuous-embedding `QuadMLP` predictor on `OneHotEuclidPair p`. -/
def quadLogitsEuclid {m : ℕ} (θ : QuadMLP p m) (e : OneHotEuclidPair p) : ZMod p → ℝ :=
  quadLogitsVec θ e.1.ofLp e.2.ofLp

/-- Continuous-embedding Stage-2 folded `QuadMLP` predictor on `OneHotEuclidPair p`. -/
def foldedQuadLogitsEuclid {m : ℕ} (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (θ : QuadMLP p m) (e : OneHotEuclidPair p) : ZMod q → ℝ :=
  foldModHead p q π_in π_out (quadLogitsVec θ e.1.ofLp e.2.ofLp)

private theorem euclid_dist_eq_l2NormVec (u v : EuclideanSpace ℝ (ZMod p)) :
    dist u v = l2NormVec (fun i => u.ofLp i - v.ofLp i) := by
  rw [EuclideanSpace.dist_eq]
  unfold l2NormVec l2NormSqVec
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

private theorem mem_closedEBall_euclidPair_iff (x y : OneHotEuclidPair p) {r : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.closedEBall x (ENNReal.ofReal r) ↔
      l2NormVec (fun i => y.1.ofLp i - x.1.ofLp i) ≤ r ∧
      l2NormVec (fun i => y.2.ofLp i - x.2.ofLp i) ≤ r := by
  rw [Metric.mem_closedEBall, edist_dist, ENNReal.ofReal_le_ofReal_iff hr,
    Prod.dist_eq, max_le_iff, euclid_dist_eq_l2NormVec, euclid_dist_eq_l2NormVec]

/-- **Canonical `Objects.Derived.embeddedCertifiedRadius` Bracket for Task 1:**
for every `p ≥ 2`, `π : Equiv.Perm (ZMod p)`, and `(a, b)`, `embeddedCertifiedRadius` of
`fourierQuadMLP π` on `OneHotEuclidPair p` satisfies
`1 / (50 √p) ≤ embeddedCertifiedRadius ≤ √2`. -/
theorem fourier_circuit_embeddedCertifiedRadius_task1 (hp : 2 ≤ p)
    (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    ENNReal.ofReal (1 / (50 * Real.sqrt (p : ℝ))) ≤
      embeddedCertifiedRadius (oneHotPairEuclid (p := p))
        (quadLogitsEuclid (fourierQuadMLP π))
        (fun z y => strictZeroOneLoss z y = 0)
        (a, b) (relabelTarget π (a, b)) ∧
    embeddedCertifiedRadius (oneHotPairEuclid (p := p))
        (quadLogitsEuclid (fourierQuadMLP π))
        (fun z y => strictZeroOneLoss z y = 0)
        (a, b) (relabelTarget π (a, b)) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  constructor
  · apply le_certifiedRadius
    intro e he
    have hr_nn : 0 ≤ 1 / (50 * Real.sqrt (p : ℝ)) := by positivity
    rw [mem_closedEBall_euclidPair_iff _ _ hr_nn] at he
    let δ_a : ZMod p → ℝ := fun i => e.1.ofLp i - oneHot a i
    let δ_b : ZMod p → ℝ := fun i => e.2.ofLp i - oneHot b i
    have hfa : e.1.ofLp = fun i => oneHot a i + δ_a i := by funext i; simp [δ_a]
    have hfb : e.2.ofLp = fun i => oneHot b i + δ_b i := by funext i; simp [δ_b]
    unfold quadLogitsEuclid
    rw [hfa, hfb]
    exact (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b he.1 he.2).2
  · unfold embeddedCertifiedRadius certifiedRadius
    refine iSup_le fun r => iSup_le fun hr => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨δ_a, δ_b, hda, hdb, hfail⟩ :=
      (fourier_circuit_robustness_bracket_task1 hp π a b).2
    let e_adv : OneHotEuclidPair p :=
      (WithLp.toLp 2 (fun i => oneHot a i + δ_a i), WithLp.toLp 2 (fun i => oneHot b i + δ_b i))
    have hmem : e_adv ∈ Metric.closedEBall (oneHotPairEuclid (a, b)) r := by
      have hle_sqrt2 : e_adv ∈ Metric.closedEBall (oneHotPairEuclid (a, b))
          (ENNReal.ofReal (Real.sqrt 2)) := by
        rw [mem_closedEBall_euclidPair_iff _ _ (Real.sqrt_nonneg 2)]
        have h1 : (fun i => e_adv.1.ofLp i - (oneHotPairEuclid (a, b)).1.ofLp i) = δ_a := by
          funext i; simp [e_adv, oneHotPairEuclid]
        have h2 : (fun i => e_adv.2.ofLp i - (oneHotPairEuclid (a, b)).2.ofLp i) = δ_b := by
          funext i; simp [e_adv, oneHotPairEuclid]
        rw [h1, h2, hda, hdb]
        exact ⟨le_rfl, Real.sqrt_nonneg 2⟩
      exact Metric.closedEBall_subset_closedEBall hlt.le hle_sqrt2
    have hok := hr e_adv hmem
    change strictZeroOneLoss
      (quadLogitsVec (fourierQuadMLP π) (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
      (relabelTarget π (a, b)) = 0 at hok
    linarith

/-- **Canonical `Objects.Derived.embeddedCertifiedRadius` Bracket for Task 2:**
for every `2 ≤ q ≤ p`, `(π_in, π_out)`, and `(a, b)`, `embeddedCertifiedRadius` of
`foldModHead ∘ fourierQuadMLP π_in` satisfies
`1 / (50 * (p/q + 1) * √p) ≤ embeddedCertifiedRadius ≤ √2`. -/
theorem fourier_circuit_embeddedCertifiedRadius_task2 (hq : 2 ≤ q) (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    ENNReal.ofReal (1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ≤
      embeddedCertifiedRadius (oneHotPairEuclid (p := p))
        (foldedQuadLogitsEuclid (q := q) π_in π_out (fourierQuadMLP π_in))
        (fun z y => strictZeroOneLoss z y = 0)
        (a, b) (relabelFoldTarget p q π_in π_out (a, b)) ∧
    embeddedCertifiedRadius (oneHotPairEuclid (p := p))
        (foldedQuadLogitsEuclid (q := q) π_in π_out (fourierQuadMLP π_in))
        (fun z y => strictZeroOneLoss z y = 0)
        (a, b) (relabelFoldTarget p q π_in π_out (a, b)) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  constructor
  · apply le_certifiedRadius
    intro e he
    have hr_nn : 0 ≤ 1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by positivity
    rw [mem_closedEBall_euclidPair_iff _ _ hr_nn] at he
    let δ_a : ZMod p → ℝ := fun i => e.1.ofLp i - oneHot a i
    let δ_b : ZMod p → ℝ := fun i => e.2.ofLp i - oneHot b i
    have hfa : e.1.ofLp = fun i => oneHot a i + δ_a i := by funext i; simp [δ_a]
    have hfb : e.2.ofLp = fun i => oneHot b i + δ_b i := by funext i; simp [δ_b]
    unfold foldedQuadLogitsEuclid
    rw [hfa, hfb]
    exact (fourier_circuit_certified_robust_radius_task2 π_in π_out a b δ_a δ_b he.1 he.2).2
  · unfold embeddedCertifiedRadius certifiedRadius
    refine iSup_le fun r => iSup_le fun hr => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨δ_a, δ_b, hda, hdb, hfail⟩ :=
      (fourier_circuit_robustness_bracket_task2 hq hqp π_in π_out a b).2
    let e_adv : OneHotEuclidPair p :=
      (WithLp.toLp 2 (fun i => oneHot a i + δ_a i), WithLp.toLp 2 (fun i => oneHot b i + δ_b i))
    have hmem : e_adv ∈ Metric.closedEBall (oneHotPairEuclid (a, b)) r := by
      have hle_sqrt2 : e_adv ∈ Metric.closedEBall (oneHotPairEuclid (a, b))
          (ENNReal.ofReal (Real.sqrt 2)) := by
        rw [mem_closedEBall_euclidPair_iff _ _ (Real.sqrt_nonneg 2)]
        have h1 : (fun i => e_adv.1.ofLp i - (oneHotPairEuclid (a, b)).1.ofLp i) = δ_a := by
          funext i; simp [e_adv, oneHotPairEuclid]
        have h2 : (fun i => e_adv.2.ofLp i - (oneHotPairEuclid (a, b)).2.ofLp i) = δ_b := by
          funext i; simp [e_adv, oneHotPairEuclid]
        rw [h1, h2, hda, hdb]
        exact ⟨le_rfl, Real.sqrt_nonneg 2⟩
      exact Metric.closedEBall_subset_closedEBall hlt.le hle_sqrt2
    have hok := hr e_adv hmem
    change strictZeroOneLoss
      (foldModHead p q π_in π_out
        (quadLogitsVec (fourierQuadMLP π_in)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
      (relabelFoldTarget p q π_in π_out (a, b)) = 0 at hok
    linarith

/-- **Canonical `Objects.Derived.advEnnRisk` Zero-Adversarial-Risk Theorem (Task 1)**:
on any `Setup` over `OneHotEuclidPair p` whose `dataLaw` is supported on clean embedded
`(oneHotPairEuclid (a, b), relabelTarget π (a, b))` pairs, whose model is `quadLogitsEuclid`, and
whose pointwise loss matches `strictZeroOneLoss`, the population adversarial risk `advEnnRisk`
under `ThreatModel.ball (1 / (50 * √p))` is identically `0` (hence clean `ennRisk = 0` too). -/
theorem fourier_circuit_advEnnRisk_zero_task1 {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    (π : Equiv.Perm (ZMod p))
    (s : Setup (OneHotEuclidPair p) (ZMod p) (ZMod p → ℝ) (QuadMLP p (4 * p)) U T D)
    (hmodel : s.model = quadLogitsEuclid)
    (hloss : ∀ z y, s.loss z y = (strictZeroOneLoss z y : EReal))
    (hsupp : ∀ᵐ xy ∂(dataLaw s), ∃ a b : ZMod p, xy = (oneHotPairEuclid (a, b), relabelTarget π (a, b))) :
    advEnnRisk s
      (ThreatModel.ball (1 / (50 * Real.sqrt (p : ℝ))) (by positivity))
      (fourierQuadMLP π) = 0 := by
  have hpt_zero : ∀ᵐ xy ∂(dataLaw s),
      advPointLossENN s
        (ThreatModel.ball (1 / (50 * Real.sqrt (p : ℝ))) (by positivity))
        (fourierQuadMLP π) xy = 0 := by
    filter_upwards [hsupp] with xy hxy
    rcases hxy with ⟨a, b, rfl⟩
    apply le_antisymm _ bot_le
    unfold advPointLossENN ThreatModel.ball
    dsimp only
    refine iSup_le fun e' => iSup_le fun he' => ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff,
      euclid_dist_eq_l2NormVec, euclid_dist_eq_l2NormVec] at he'
    let δ_a : ZMod p → ℝ := fun i => e'.1.ofLp i - oneHot a i
    let δ_b : ZMod p → ℝ := fun i => e'.2.ofLp i - oneHot b i
    have hfa : e'.1.ofLp = fun i => oneHot a i + δ_a i := by funext i; simp [δ_a]
    have hfb : e'.2.ofLp = fun i => oneHot b i + δ_b i := by funext i; simp [δ_b]
    unfold pointLossENN pointLoss
    rw [hmodel, hloss]
    unfold quadLogitsEuclid
    rw [hfa, hfb]
    have h0 := (fourier_circuit_certified_robust_radius_task1 π a b δ_a δ_b he'.1 he'.2).2
    rw [h0]
    simp
  unfold advEnnRisk
  rw [lintegral_eq_zero_iff']
  · exact hpt_zero
  · exact AEMeasurable.congr (f := fun _ => (0 : ℝ≥0∞)) aemeasurable_const
      (hpt_zero.mono fun _ h => h.symm)

/-- **Theorem Family (`advEnnRisk = 0` under `ThreatModel.ball (1 / (50 √p))`)**. -/
def fourierTask1AdvRiskZeroFamily {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D] (π : Equiv.Perm (ZMod p)) :
    TheoremFamily (Setup (OneHotEuclidPair p) (ZMod p) (ZMod p → ℝ) (QuadMLP p (4 * p)) U T D) where
  region := fun s =>
    s.model = quadLogitsEuclid ∧
    (∀ z y, s.loss z y = (strictZeroOneLoss z y : EReal)) ∧
    (∀ᵐ xy ∂(dataLaw s), ∃ a b : ZMod p, xy = (oneHotPairEuclid (a, b), relabelTarget π (a, b)))
  conclusion := fun s =>
    advEnnRisk s
      (ThreatModel.ball (1 / (50 * Real.sqrt (p : ℝ))) (by positivity))
      (fourierQuadMLP π) = 0
  family := .robustness
  signature := ⟨.perturbationRobustness, .valueBound, .deterministic, .exact⟩
  proved := fun s ⟨hm, hl, hsupp⟩ => fourier_circuit_advEnnRisk_zero_task1 π s hm hl hsupp

/-- **Theorem Family (Clean `ennRisk = 0` on the same embedded Task-1 region)**. -/
def fourierTask1CleanRiskZeroFamily {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D] (π : Equiv.Perm (ZMod p)) :
    TheoremFamily (Setup (OneHotEuclidPair p) (ZMod p) (ZMod p → ℝ) (QuadMLP p (4 * p)) U T D) where
  region := fun s =>
    s.model = quadLogitsEuclid ∧
    (∀ z y, s.loss z y = (strictZeroOneLoss z y : EReal)) ∧
    (∀ᵐ xy ∂(dataLaw s), ∃ a b : ZMod p, xy = (oneHotPairEuclid (a, b), relabelTarget π (a, b)))
  conclusion := fun s => ennRisk s (fourierQuadMLP π) = 0
  family := .robustness
  signature := ⟨.populationRisk, .valueBound, .deterministic, .exact⟩
  proved := fun s hs =>
    le_antisymm
      ((ennRisk_le_advEnnRisk s
        (ThreatModel.ball (1 / (50 * Real.sqrt (p : ℝ))) (by positivity))
        (fourierQuadMLP π)).trans
        (le_of_eq ((fourierTask1AdvRiskZeroFamily π).proved s hs)))
      bot_le

/-- **Kernel-checked Dominance**: zero adversarial risk `advEnnRisk = 0` strictly implies zero
clean population risk `ennRisk = 0` via `Objects.Derived.ennRisk_le_advEnnRisk`. -/
theorem fourierTask1AdvRiskZero_dominates_cleanRiskZero {U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D] (π : Equiv.Perm (ZMod p)) :
    Dominates
      (fourierTask1AdvRiskZeroFamily (U := U) (T := T) (D := D) π).toClaimSpec
      (fourierTask1CleanRiskZeroFamily (U := U) (T := T) (D := D) π).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun s _ hadv => ?_⟩
  exact le_antisymm
    ((ennRisk_le_advEnnRisk s
      (ThreatModel.ball (1 / (50 * Real.sqrt (p : ℝ))) (by positivity))
      (fourierQuadMLP π)).trans (le_of_eq hadv))
    bot_le

/-- **Theorem Family (Task-1 `embeddedCertifiedRadius` Bracket over `relabelRegion`)**. -/
def fourierTask1CertifiedRadiusFamily (hp : 2 ≤ p) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b : ZMod p,
        ENNReal.ofReal (1 / (50 * Real.sqrt (p : ℝ))) ≤
          embeddedCertifiedRadius (oneHotPairEuclid (p := p))
            (quadLogitsEuclid (fourierQuadMLP π))
            (fun z y => strictZeroOneLoss z y = 0)
            (a, b) (relabelTarget π (a, b)) ∧
        embeddedCertifiedRadius (oneHotPairEuclid (p := p))
            (quadLogitsEuclid (fourierQuadMLP π))
            (fun z y => strictZeroOneLoss z y = 0)
            (a, b) (relabelTarget π (a, b)) ≤
          ENNReal.ofReal (Real.sqrt 2)
  family := .robustness
  signature := ⟨.perturbationRobustness, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, fun a b => fourier_circuit_embeddedCertifiedRadius_task1 hp π a b⟩

/-- **Theorem Family (Task-1 `ℓ_∞` Certified Robustness over `relabelRegion`)**. -/
def fourierTask1LinfRobustFamily (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) O Θ U n) where
  region := relabelRegion p O Θ U n
  conclusion := fun s =>
    ∃ π : Equiv.Perm (ZMod p),
      s.world.task = relabelTask π ∧
      ∀ a b : ZMod p, ∀ δ_a δ_b : ZMod p → ℝ,
        (∀ i : ZMod p, |δ_a i| ≤ 1 / (50 * (p : ℝ))) →
        (∀ i : ZMod p, |δ_b i| ≤ 1 / (50 * (p : ℝ))) →
        strictZeroOneLoss
          (quadLogitsVec (fourierQuadMLP π)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelTarget π (a, b)) = 0
  family := .robustness
  signature := ⟨.perturbationRobustness, .valueBound, .existential, .upper⟩
  proved := by
    intro s hs
    obtain ⟨π, htask, _⟩ := hs.2
    exact ⟨π, htask, fun a b δ_a δ_b ha hb =>
      fourier_circuit_certified_robust_linf_task1 π a b δ_a δ_b ha hb⟩

/-- **Kernel-checked Dominance**: the `ℓ₂` `embeddedCertifiedRadius` bracket over `relabelRegion`
dominates the `ℓ_∞` certified robustness family (every `1 / (50 p)` `ℓ_∞` box embeds inside the
`1 / (50 √p)` `ℓ₂` ball). -/
theorem fourierTask1CertifiedRadius_dominates_linf (hp : 2 ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    Dominates
      (fourierTask1CertifiedRadiusFamily (p := p) hp O Θ U n).toClaimSpec
      (fourierTask1LinfRobustFamily (p := p) O Θ U n).toClaimSpec := by
  refine ⟨fun _ hs => hs, fun _ _ ⟨π, htask, _⟩ =>
    ⟨π, htask, fun a b δ_a δ_b ha hb =>
      fourier_circuit_certified_robust_linf_task1 π a b δ_a δ_b ha hb⟩⟩

/-- **Theorem Family (Task-2 `embeddedCertifiedRadius` Bracket over `foldedRegion`)**. -/
def fourierTask2CertifiedRadiusFamily (hq : 2 ≤ q) (hqp : q ≤ p)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedRegion p q O Θ U n
  conclusion := fun s =>
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      ∀ a b : ZMod p,
        ENNReal.ofReal (1 / (50 * ((p / q + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ))) ≤
          embeddedCertifiedRadius (oneHotPairEuclid (p := p))
            (foldedQuadLogitsEuclid (q := q) π_in π_out (fourierQuadMLP π_in))
            (fun z y => strictZeroOneLoss z y = 0)
            (a, b) (relabelFoldTarget p q π_in π_out (a, b)) ∧
        embeddedCertifiedRadius (oneHotPairEuclid (p := p))
            (foldedQuadLogitsEuclid (q := q) π_in π_out (fourierQuadMLP π_in))
            (fun z y => strictZeroOneLoss z y = 0)
            (a, b) (relabelFoldTarget p q π_in π_out (a, b)) ≤
          ENNReal.ofReal (Real.sqrt 2)
  family := .robustness
  signature := ⟨.perturbationRobustness, .valueBound, .existential, .exact⟩
  proved := by
    intro s hs
    obtain ⟨π_in, π_out, htask, _⟩ := hs.2
    exact ⟨π_in, π_out, htask, fun a b =>
      fourier_circuit_embeddedCertifiedRadius_task2 hq hqp π_in π_out a b⟩

end SpineGrounding

end OpenTheory.Theorems.Instances.ModArith.Robustness
