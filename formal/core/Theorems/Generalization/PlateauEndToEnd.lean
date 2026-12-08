import Theorems.Optimization.StoppingRule
import Theorems.Optimization.BalancedPlateau
import Theorems.Generalization.TruncationRank
import Objects.Protocol
import Objects.Setup
import Objects.Derived
import Assumptions.Joint
import Assumptions.Learner.Optimizer
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-!
# End-to-End Singular Plateau Generalization & Honest Bayes-Separation Open Claims (`Theorems/Generalization/PlateauEndToEnd.lean`)

Layer 5 (`Theorems.Generalization.PlateauEndToEnd`) composes the optimization plateau stack
(`PlateauEstimator`, `BalancedPlateau`, `StoppingRule`) with the truncated-SVD statistical risk
stack (`TruncationRisk`, `TruncationRank`) on `Objects.Protocol.GaussianMatrixProtocol`:

1. **Good event (`good_event`)**: outside measurable events `bad n` with `P(bad n) → 0`,
   `‖Ĉ_n Ĉ_nᵀ - W₀ W₀ᵀ‖ ≤ h`.
2. **Aligned end-to-end (`gd_plateau_end_to_end`)**: off `bad n`, aligned gradient flow reaches
   `Ŵ_n = trunc (s2 / 2) Ĉ_n` at time `√(2 / s2) log(1 / ε)` (`ε → 0⁺`), and
   `n · E ‖Ŵ_n - W₀‖²_HS → r (M + N - r)` (asymptotic KL risk `r (M + N - r) / 2`).
3. **Balanced generic end-to-end (`balanced_plateau_end_to_end`)**: removes SVD alignment,
   monotonicity, and width restrictions via `LayerBalanced` + `GenericDualInit`, strictly
   dominating `gdPlateauEndToEnd_theoremFamily` (`balancedEndToEnd_dominates_alignedEndToEnd`).
4. **Operational stopping-rule end-to-end (`stopping_rule_end_to_end`)**: stopping at
   `scaledHitTime (3/2) trainLoss ρ` (with certified `HitsThreshold`) recovers `Ŵ_n` off `bad n`
   with asymptotic risk `r (M + N - r)`.
5. **Anti-hollowness & Honest Open Claims (`S2-GAP-12`)**: the legacy cited-formula conjunct
   (`RRRLearningCoefficient.rlct8`) is stripped. The Aoyagi–Watanabe (2005) reduced-rank regression
   RLCT lower bound `λ ≥ r (M + N - r) / 2 + 1 / 2` and Watanabe's asymptotic Bayes predictive-mean
   risk separation are formalized as first-class zero-`sorry` `Problems.OpenClaim`s grounded
   directly in `Objects.Derived.{IsRLCT, gibbsPosterior, bayesPredictiveMean}`, carrying a
   kernel-proved `Witnessed` non-vacuity certificate (`rrrRLCTRegion_witnessed`).
-/

noncomputable section
open Set Real Filter Topology Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open OpenTheory.HilbertSchmidt OpenTheory.RankTruncation OpenTheory.Perturbation
open OpenTheory.Foundations.LinearAlgebra OpenTheory.Foundations.ODE
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Joint OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Problems
open OpenTheory.Theorems.Generalization.TruncationRisk
open OpenTheory.Theorems.Generalization.TruncationRank
open OpenTheory.Theorems.Optimization.PlateauFlow
open OpenTheory.Theorems.Optimization.BalancedFlow
open OpenTheory.Theorems.Optimization.PlateauEstimator
open OpenTheory.Theorems.Optimization.StoppingRule
open OpenTheory.Theorems.Optimization.BalancedPlateau

namespace OpenTheory.Theorems.Generalization.PlateauEndToEnd

variable {M N H : ℕ}

local notation "EM" => EuclideanSpace ℝ (Fin M)
local notation "EN" => EuclideanSpace ℝ (Fin N)
local notation "Noise" => EuclideanSpace ℝ (Fin N × Fin M)

/-- Canonical `Objects.Protocol.GaussianMatrixProtocol` for reduced-rank regression with
i.i.d. `N(0, 1)` Gaussian matrix noise `Ĉ_n(x) = W₀ + n^{-1/2} Z(x)`. -/
def rrrProtocol (W₀ : Matrix (Fin N) (Fin M) ℝ) : GaussianMatrixProtocol EM EN Noise :=
  iidGaussianMatrixProtocol (EuclideanSpace.basisFun (Fin M) ℝ)
    (EuclideanSpace.basisFun (Fin N) ℝ) (toEuclideanLin W₀)

/-- The noisy data matrix `W₀ + n^{-1/2} Z(x)` as a linear operator `EM →ₗ[ℝ] EN`. -/
def dataOp (W₀ : Matrix (Fin N) (Fin M) ℝ) (n : ℕ) (x : Noise) : EM →ₗ[ℝ] EN :=
  (rrrProtocol W₀).obsOp n x

/-! ### Concentration: the Weyl spectral-gap good event -/

/-- Chebyshev inequality for the Gaussian norm: `P(a < c ‖x‖) ≤ c² E‖x‖² / a²`. -/
theorem measure_lt_norm_le {c a : ℝ} (ha : 0 < a) :
    stdGaussian Noise {x | a < c * ‖x‖} ≤
      ENNReal.ofReal ((∫ x, (c * ‖x‖) ^ 2 ∂stdGaussian Noise) / a ^ 2) := by
  have hint : Integrable (fun x : Noise => (c * ‖x‖) ^ 2) (stdGaussian Noise) := by
    simpa [mul_pow] using (GaussianQuadratic.integrable_norm_pow (G := Noise) 2).const_mul (c ^ 2)
  calc stdGaussian Noise {x | a < c * ‖x‖}
      ≤ stdGaussian Noise {x | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal ((c * ‖x‖) ^ 2)} := by
        refine measure_mono fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le (le_of_lt hx) 2)
    _ ≤ (∫⁻ x, ENNReal.ofReal ((c * ‖x‖) ^ 2) ∂stdGaussian Noise) / ENNReal.ofReal (a ^ 2) :=
        meas_ge_le_lintegral_div (by fun_prop) (by simp [ha.ne']) ENNReal.ofReal_ne_top
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _),
          ENNReal.ofReal_div_of_pos (by positivity)]

/-- **Good event.** For any `h > 0`, outside measurable events `bad n` of vanishing probability,
`‖Ĉ_n Ĉ_nᵀ - W₀ W₀ᵀ‖ ≤ h`. -/
theorem good_event (W₀ : Matrix (Fin N) (Fin M) ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ bad : ℕ → Set Noise, (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian Noise (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        opn (gramL (dataOp W₀ n x) - gramL (toEuclideanLin W₀)) ≤ h := by
  set bE := EuclideanSpace.basisFun (Fin M) ℝ
  set bF := EuclideanSpace.basisFun (Fin N) ℝ
  set w := opn (toEuclideanLin W₀)
  have hw : 0 ≤ w := opn_nonneg _
  obtain ⟨c₀, hc₀, hc⟩ := exists_hs_le bE (noiseOp bE bF)
  set κ := min 1 (h / (2 * w + 1))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ2 : κ * (2 * w + 1) ≤ h := by
    have := min_le_right 1 (h / (2 * w + 1))
    calc κ * (2 * w + 1) ≤ h / (2 * w + 1) * (2 * w + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = h := by field_simp
  refine ⟨fun n => {x | κ * Real.sqrt n < (c₀ + 1) * ‖x‖}, fun n => ?_, ?_, ?_⟩
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · set K := ∫ x, ((c₀ + 1) * ‖x‖) ^ 2 ∂stdGaussian Noise
    have hbound : ∀ n : ℕ, 1 ≤ n → stdGaussian Noise {x | κ * Real.sqrt n < (c₀ + 1) * ‖x‖} ≤
        ENNReal.ofReal (K / κ ^ 2 / n) := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine (measure_lt_norm_le (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [mul_pow κ, Real.sq_sqrt hn'.le, div_div]
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (K / κ ^ 2 / n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le)
      ((eventually_ge_atTop 1).mono fun n hn => hbound n hn)
  · intro n hn x hx
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    set D := (Real.sqrt n)⁻¹ • noiseOp bE bF x
    have hD : hs bE D ≤ κ := by
      rw [hs_smul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]
      have := hc x
      have hx' : (c₀ + 1) * ‖x‖ ≤ κ * Real.sqrt n := not_lt.1 hx
      nlinarith [norm_nonneg x]
    have hop : opn D ≤ κ := (opNorm_le_hs bE D).trans hD
    have h1 := opn_gramL_sub_le (dataOp W₀ n x) (toEuclideanLin W₀)
    have hsub : dataOp W₀ n x - toEuclideanLin W₀ = D := by
      change (toEuclideanLin W₀ + D) - toEuclideanLin W₀ = D
      exact add_sub_cancel_left _ _
    rw [hsub] at h1
    have h2 : opn D * (2 * w + opn D) ≤ κ * (2 * w + 1) :=
      mul_le_mul hop (by linarith [min_le_left 1 (h / (2 * w + 1))])
        (by linarith [opn_nonneg D]) hκ.le
    linarith

/-! ### Honest End-to-End Theorems (Zero Hollow Cited Formulas!) -/

/-- **End-to-end gradient-descent plateau theorem (aligned start).**
1. Outside measurable events `bad n` of vanishing probability, aligned gradient flow reaches the
   hard-thresholded SVD `Ŵ_n = trunc (s2 / 2) Ĉ_n` at time `√(2 / s2) log(1 / ε)` as `ε → 0⁺`.
2. The scaled expected HS risk `n · E ‖Ŵ_n - W₀‖²_HS` converges to `r (M + N - r)`, the exact
   dimension of the rank-`r` matrix manifold (so the asymptotic KL risk is `r (M + N - r) / 2`). -/
theorem gd_plateau_end_to_end (hHM : H ≤ M) (hHN : H ≤ N) (W₀ : Matrix (Fin N) (Fin M) ℝ)
    {s2 : ℝ} (hs2 : 0 < s2)
    (hfloor : HasSpectralFloor finrank_EM finrank_EN (toEuclideanLin W₀) s2)
    (hrH : countIn (gramL_isSymmetric (toEuclideanLin W₀)) finrank_EN (Set.Ici s2) ≤ H) :
    (∃ bad : ℕ → Set Noise, (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian Noise (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        ∀ (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (σ : ℕ → ℝ),
        U * Uᵀ = 1 → V * Vᵀ = 1 → Uᵀ * toEuclideanLin.symm (dataOp W₀ n x) * V = diagData σ →
        Antitone σ → ∀ σmin, 0 < σmin → (∀ k, σmin ≤ σ k) →
        ∀ δ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
          (∀ t, HasDerivAt f (gradField (toEuclideanLin.symm (dataOp W₀ n x)) (f t)) t) →
          rotate U V (f 0) = initState ε → ∀ i j,
            |prodBA (f (√(2 / s2) * log (1 / ε))) i j -
              toEuclideanLin.symm (trunc finrank_EN (dataOp W₀ n x) (s2 / 2)) i j| < δ) ∧
    Tendsto (scaledTruncationRisk finrank_EN (EuclideanSpace.basisFun (Fin M) ℝ)
        (rrrProtocol W₀) (s2 / 2))
      atTop (𝓝 (ENNReal.ofReal (rankManifoldDim finrank_EN (toEuclideanLin W₀) s2 M N))) := by
  obtain ⟨bad, hmeas, hlim, hgood⟩ := good_event W₀ (h := s2 / 4) (by positivity)
  refine ⟨⟨bad, hmeas, hlim, ?_⟩, ?_⟩
  · intro n hn x hx U V σ hU hV hsvd hanti σmin hmin hσ δ hδ
    have hclose : opn (gramL (toEuclideanLin (toEuclideanLin.symm (dataOp W₀ n x))) -
        gramL (toEuclideanLin W₀)) ≤ s2 / 4 := by
      rw [LinearEquiv.apply_symm_apply]; exact hgood n hn x hx
    have := plateau_eq_trunc hHM hHN hU hV hsvd hanti hmin hσ hs2 hfloor.1 hclose hrH hδ
    simpa only [LinearEquiv.apply_symm_apply] using this
  · exact tendsto_risk_iid_protocol finrank_EM finrank_EN
      (EuclideanSpace.basisFun (Fin M) ℝ) (EuclideanSpace.basisFun (Fin N) ℝ)
      (by positivity : (0 : ℝ) < s2 / 2) (by linarith) hfloor

/-- **End-to-end gradient-descent plateau theorem (balanced generic initialization, no SVD alignment).**
1. Outside measurable events `bad n` of vanishing probability, `‖Ĉ_n Ĉ_nᵀ - W₀ W₀ᵀ‖ ≤ s2 / 4` and
   gradient flow from ANY `LayerBalanced` start `ε • q₀` satisfying `GenericDualInit` reaches
   `Ŵ_n = trunc (s2 / 2) Ĉ_n` at time `√(2 / s2) log(1 / ε)` as `ε → 0⁺`.
2. `n · E ‖Ŵ_n - W₀‖²_HS → r (M + N - r)`. -/
theorem balanced_plateau_end_to_end (W₀ : Matrix (Fin N) (Fin M) ℝ)
    {s2 : ℝ} (hs2 : 0 < s2)
    (hfloor : HasSpectralFloor finrank_EM finrank_EN (toEuclideanLin W₀) s2) :
    (∃ bad : ℕ → Set Noise, (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian Noise (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        opn (gramL (dataOp W₀ n x) - gramL (toEuclideanLin W₀)) ≤ s2 / 4 ∧
        ∀ (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (σ : ℕ → ℝ),
        U * Uᵀ = 1 → V * Vᵀ = 1 → Uᵀ * toEuclideanLin.symm (dataOp W₀ n x) * V = diagData σ →
        (∀ k, 0 ≤ σ k) →
        ∀ (q₀ : State M N H), LayerBalanced (Amat q₀) (Bmat q₀) →
        GenericDualInit
          (Finset.univ.filter (fun a : Fin M ⊕ Fin N => 1 < lamD σ a * √(2 / s2)))
          (Riccati.gvec (wD (M := M) (N := N)) (cl (Zmat (rotate U V q₀)))) →
        ∀ δ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
          (∀ t, HasDerivAt f (gradField (toEuclideanLin.symm (dataOp W₀ n x)) (f t)) t) →
          f 0 = ε • q₀ → ∀ i j,
            |prodBA (f (√(2 / s2) * log (1 / ε))) i j -
              toEuclideanLin.symm (trunc finrank_EN (dataOp W₀ n x) (s2 / 2)) i j| < δ) ∧
    Tendsto (scaledTruncationRisk finrank_EN (EuclideanSpace.basisFun (Fin M) ℝ)
        (rrrProtocol W₀) (s2 / 2))
      atTop (𝓝 (ENNReal.ofReal (rankManifoldDim finrank_EN (toEuclideanLin W₀) s2 M N))) := by
  obtain ⟨bad, hmeas, hlim, hgood⟩ := good_event W₀ (h := s2 / 4) (by positivity)
  refine ⟨⟨bad, hmeas, hlim, fun n hn x hx => ⟨hgood n hn x hx, ?_⟩⟩, ?_⟩
  · intro U V σ hU hV hsvd hσ0 q₀ hbal hgen δ hδ
    have hclose : opn (gramL (toEuclideanLin (toEuclideanLin.symm (dataOp W₀ n x))) -
        gramL (toEuclideanLin W₀)) ≤ s2 / 4 := by
      rw [LinearEquiv.apply_symm_apply]; exact hgood n hn x hx
    have := balanced_plateau_eq_trunc hU hV hsvd hσ0 hs2 hfloor.1 hclose q₀ hbal hgen hδ
    simpa only [LinearEquiv.apply_symm_apply] using this
  · exact tendsto_risk_iid_protocol finrank_EM finrank_EN
      (EuclideanSpace.basisFun (Fin M) ℝ) (EuclideanSpace.basisFun (Fin N) ℝ)
      (by positivity : (0 : ℝ) < s2 / 2) (by linarith) hfloor

/-- **The operational `(3/2) t̂` stopping rule, end to end.** For any `0 < ρ ≤ s2 / 4`, outside
measurable events of vanishing probability, gradient flow hits loss threshold `ρ` (`HitsThreshold`)
and stopping at `scaledHitTime (3/2) trainLoss ρ` recovers `Ŵ_n = trunc (s2 / 2) Ĉ_n` (whose
asymptotic scaled HS risk is `r (M + N - r)`). -/
theorem stopping_rule_end_to_end (hHM : H ≤ M) (hHN : H ≤ N) (W₀ : Matrix (Fin N) (Fin M) ℝ)
    {s2 ρ : ℝ} (hs2 : 0 < s2) (hρ0 : 0 < ρ) (hρ : ρ ≤ s2 / 4)
    (hfloor : HasSpectralFloor finrank_EM finrank_EN (toEuclideanLin W₀) s2)
    (hrH : countIn (gramL_isSymmetric (toEuclideanLin W₀)) finrank_EN (Set.Ici s2) ≤ H) :
    (∃ bad : ℕ → Set Noise, (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian Noise (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        ∀ (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (σ : ℕ → ℝ),
        U * Uᵀ = 1 → V * Vᵀ = 1 → Uᵀ * toEuclideanLin.symm (dataOp W₀ n x) * V = diagData σ →
        Antitone σ → ∀ σmin, 0 < σmin → (∀ k, σmin ≤ σ k) →
        ∀ δ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
          (∀ t, HasDerivAt f (gradField (toEuclideanLin.symm (dataOp W₀ n x)) (f t)) t) →
          rotate U V (f 0) = initState ε →
          HitsThreshold trainLoss ρ (toEuclideanLin.symm (dataOp W₀ n x)) (trajNN f) ∧
            ∀ i j,
              |prodBA (f (scaledHitTimeNN (toEuclideanLin.symm (dataOp W₀ n x)) f ρ : ℝ)) i j -
                toEuclideanLin.symm (trunc finrank_EN (dataOp W₀ n x) (s2 / 2)) i j| < δ) ∧
    Tendsto (scaledTruncationRisk finrank_EN (EuclideanSpace.basisFun (Fin M) ℝ)
        (rrrProtocol W₀) (s2 / 2))
      atTop (𝓝 (ENNReal.ofReal (rankManifoldDim finrank_EN (toEuclideanLin W₀) s2 M N))) := by
  set h := min (s2 / 8) (ρ / (2 * (N + 1)))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hh8 : h ≤ s2 / 8 := min_le_left _ _
  have hNh : N * h < ρ := by
    have h1 : h ≤ ρ / (2 * (N + 1)) := min_le_right _ _
    have h2 : (N : ℝ) * (ρ / (2 * (N + 1))) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    calc (N : ℝ) * h ≤ N * (ρ / (2 * (N + 1))) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ < ρ := h2
  obtain ⟨bad, hmeas, hlim, hgood⟩ := good_event W₀ hh
  refine ⟨⟨bad, hmeas, hlim, ?_⟩, ?_⟩
  · intro n hn x hx U V σ hU hV hsvd hanti σmin hmin hσ δ hδ
    have hclose : opn (gramL (toEuclideanLin (toEuclideanLin.symm (dataOp W₀ n x))) -
        gramL (toEuclideanLin W₀)) ≤ h := by
      rw [LinearEquiv.apply_symm_apply]; exact hgood n hn x hx
    have := stopping_rule_operational hHM hHN hU hV hsvd hanti hmin hσ hs2 hh.le hh8 hfloor.1
      hclose hrH hNh hρ hδ
    simpa only [LinearEquiv.apply_symm_apply] using this
  · exact tendsto_risk_iid_protocol finrank_EM finrank_EN
      (EuclideanSpace.basisFun (Fin M) ℝ) (EuclideanSpace.basisFun (Fin N) ℝ)
      (by positivity : (0 : ℝ) < s2 / 2) (by linarith) hfloor

/-! ### First-Class `Problems.TheoremFamily` Exports & End-to-End Dominance -/

/-- `Problems.TheoremFamily` for aligned end-to-end plateau convergence and asymptotic risk. -/
def gdPlateauEndToEnd_theoremFamily (M N H : ℕ) :
    TheoremFamily (Matrix (Fin N) (Fin M) ℝ × ℝ) where
  region := {q |
    H ≤ M ∧ H ≤ N ∧ 0 < q.2 ∧
    HasSpectralFloor finrank_EM finrank_EN (toEuclideanLin q.1) q.2 ∧
    countIn (gramL_isSymmetric (toEuclideanLin q.1)) finrank_EN (Set.Ici q.2) ≤ H}
  conclusion := fun q =>
    (∃ bad : ℕ → Set (EuclideanSpace ℝ (Fin N × Fin M)), (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian (EuclideanSpace ℝ (Fin N × Fin M)) (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        ∀ (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (σ : ℕ → ℝ),
        U * Uᵀ = 1 → V * Vᵀ = 1 → Uᵀ * toEuclideanLin.symm (dataOp q.1 n x) * V = diagData σ →
        Antitone σ → ∀ σmin, 0 < σmin → (∀ k, σmin ≤ σ k) →
        ∀ δ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
          (∀ t, HasDerivAt f (gradField (toEuclideanLin.symm (dataOp q.1 n x)) (f t)) t) →
          rotate U V (f 0) = initState ε → ∀ i j,
            |prodBA (f (√(2 / q.2) * log (1 / ε))) i j -
              toEuclideanLin.symm (trunc finrank_EN (dataOp q.1 n x) (q.2 / 2)) i j| < δ) ∧
    Tendsto (scaledTruncationRisk finrank_EN (EuclideanSpace.basisFun (Fin M) ℝ)
        (rrrProtocol q.1) (q.2 / 2))
      atTop (𝓝 (ENNReal.ofReal (rankManifoldDim finrank_EN (toEuclideanLin q.1) q.2 M N)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun q hq => gd_plateau_end_to_end hq.1 hq.2.1 q.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2

/-- `Problems.TheoremFamily` for balanced generic end-to-end plateau convergence and asymptotic
risk on the exact same carrier `Matrix (Fin N) (Fin M) ℝ × ℝ`. -/
def balancedPlateauEndToEnd_theoremFamily (M N H : ℕ) :
    TheoremFamily (Matrix (Fin N) (Fin M) ℝ × ℝ) where
  region := {q | 0 < q.2 ∧ HasSpectralFloor finrank_EM finrank_EN (toEuclideanLin q.1) q.2}
  conclusion := fun q =>
    (∃ bad : ℕ → Set (EuclideanSpace ℝ (Fin N × Fin M)), (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian (EuclideanSpace ℝ (Fin N × Fin M)) (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        opn (gramL (dataOp q.1 n x) - gramL (toEuclideanLin q.1)) ≤ q.2 / 4 ∧
        ∀ (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (σ : ℕ → ℝ),
        U * Uᵀ = 1 → V * Vᵀ = 1 → Uᵀ * toEuclideanLin.symm (dataOp q.1 n x) * V = diagData σ →
        (∀ k, 0 ≤ σ k) →
        ∀ (q₀ : State M N H), LayerBalanced (Amat q₀) (Bmat q₀) →
        GenericDualInit
          (Finset.univ.filter (fun a : Fin M ⊕ Fin N => 1 < lamD σ a * √(2 / q.2)))
          (Riccati.gvec (wD (M := M) (N := N)) (cl (Zmat (rotate U V q₀)))) →
        ∀ δ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
          (∀ t, HasDerivAt f (gradField (toEuclideanLin.symm (dataOp q.1 n x)) (f t)) t) →
          f 0 = ε • q₀ → ∀ i j,
            |prodBA (f (√(2 / q.2) * log (1 / ε))) i j -
              toEuclideanLin.symm (trunc finrank_EN (dataOp q.1 n x) (q.2 / 2)) i j| < δ) ∧
    Tendsto (scaledTruncationRisk finrank_EN (EuclideanSpace.basisFun (Fin M) ℝ)
        (rrrProtocol q.1) (q.2 / 2))
      atTop (𝓝 (ENNReal.ofReal (rankManifoldDim finrank_EN (toEuclideanLin q.1) q.2 M N)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun q hq => balanced_plateau_end_to_end q.1 hq.1 hq.2

/-- **Kernel-checked Dominance (`balancedPlateauEndToEnd ⪰ gdPlateauEndToEnd`)**: balanced generic
end-to-end plateau generalization dominates aligned `gdPlateauEndToEnd_theoremFamily` on both
assumptions and conclusions. -/
theorem balancedEndToEnd_dominates_alignedEndToEnd (M N H : ℕ) :
    Dominates
      (balancedPlateauEndToEnd_theoremFamily M N H).toClaimSpec
      (gdPlateauEndToEnd_theoremFamily M N H).toClaimSpec := by
  refine ⟨fun _ hq => ⟨hq.2.2.1, hq.2.2.2.1⟩, fun q hq hconc => ?_⟩
  rcases q with ⟨W₀, s2⟩
  obtain ⟨hHM, hHN, hs2, hfloor, hrH⟩ := hq
  obtain ⟨⟨bad, hmeas, hlim, hgood⟩, hrisk⟩ := hconc
  refine ⟨⟨bad, hmeas, hlim, ?_⟩, hrisk⟩
  intro n hn x hx U V σ hU hV hsvd hanti σmin hmin hσ δ hδ
  obtain ⟨hclose_op, hbal_conv⟩ := hgood n hn x hx
  have hpos : ∀ k, 0 < σ k := fun k => hmin.trans_le (hσ k)
  have hσ0 : ∀ k, 0 ≤ σ k := fun k => (hpos k).le
  have hUU := transpose_mul_self_of_mul_transpose hU
  have hVV := transpose_mul_self_of_mul_transpose hV
  let q₀ : State M N H := rotate Uᵀ Vᵀ (initState 1)
  have hrot_inv : ∀ p : State M N H, rotate U V (rotate Uᵀ Vᵀ p) = p := fun p => by
    simp only [rotate, Matrix.transpose_transpose]
    refine Prod.ext ?_ ?_
    · show (Matrix.of p.1 * Vᵀ) * V = Matrix.of p.1
      rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
    · show Uᵀ * (U * Matrix.of p.2) = Matrix.of p.2
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hrot_inv' : ∀ p : State M N H, rotate Uᵀ Vᵀ (rotate U V p) = p := fun p => by
    simp only [rotate, Matrix.transpose_transpose]
    refine Prod.ext ?_ ?_
    · show (Matrix.of p.1 * V) * Vᵀ = Matrix.of p.1
      rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    · show U * (Uᵀ * Matrix.of p.2) = Matrix.of p.2
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hrot_q₀ : rotate U V q₀ = initState 1 := hrot_inv (initState 1)
  have hbal_q₀ : LayerBalanced (Amat q₀) (Bmat q₀) := by
    rw [← layerBalanced_rotate_iff hU hV q₀, hrot_q₀]
    exact initState_layerBalanced hHM hHN 1
  have hclose : opn (gramL (toEuclideanLin (toEuclideanLin.symm (dataOp W₀ n x))) -
      gramL (toEuclideanLin W₀)) ≤ s2 / 4 := by
    rw [LinearEquiv.apply_symm_apply]; exact hclose_op
  have hgen : GenericDualInit
      (Finset.univ.filter (fun a : Fin M ⊕ Fin N => 1 < lamD σ a * √(2 / s2)))
      (Riccati.gvec (wD (M := M) (N := N)) (cl (Zmat (rotate U V q₀)))) := by
    rw [hrot_q₀]
    refine genericDualInit_initState_one hHM hHN _ fun a ha => ?_
    have hlt : 1 < lamD σ a * √(2 / s2) := (Finset.mem_filter.mp ha).2
    have hcpos : 0 < √(2 / s2) := Real.sqrt_pos.2 (by positivity)
    have hc2 : √(2 / s2) ^ 2 = 2 / s2 := Real.sq_sqrt (by positivity)
    rcases a with j | i
    · simp only [lamD] at hlt
      by_cases hjN : (j : ℕ) < N
      · rw [ite_eq_left hjN] at hlt
        by_cases hjH : (j : ℕ) < H
        · exact ⟨j, rfl, hjH, hjN⟩
        · have hsq := sq_lt_of_ge hU hV hsvd hanti hpos hs2 hfloor.1 hclose hrH hjN j.2
            (not_lt.mp hjH)
          have h1 : (1 : ℝ) ^ 2 < (σ j * √(2 / s2)) ^ 2 :=
            pow_lt_pow_left₀ hlt zero_le_one (by norm_num)
          rw [one_pow, mul_pow, hc2] at h1
          have h2 : σ j ^ 2 * (2 / s2) < (s2 / 2) * (2 / s2) :=
            mul_lt_mul_of_pos_right hsq (by positivity)
          have h3 : (s2 / 2) * (2 / s2) = 1 := by field_simp
          linarith
      · rw [ite_eq_right hjN] at hlt
        linarith
    · simp only [lamD] at hlt
      split_ifs at hlt <;> nlinarith [hσ0 i, hcpos]
  filter_upwards [hbal_conv U V σ hU hV hsvd hσ0 q₀ hbal_q₀ hgen δ hδ] with ε hε f hf hf0 i j
  have hf0' : f 0 = ε • q₀ := by
    have h1 := congrArg (rotate Uᵀ Vᵀ) hf0
    rw [hrot_inv', ← smul_initState_one ε, rotate_smul] at h1
    exact h1
  exact hε f hf hf0' i j

/-- `Problems.TheoremFamily` for operational `(3/2) t̂` stopping-rule end-to-end generalization. -/
def stoppingRuleEndToEnd_theoremFamily (M N H : ℕ) :
    TheoremFamily (Matrix (Fin N) (Fin M) ℝ × ℝ × ℝ) where
  region := {q |
    H ≤ M ∧ H ≤ N ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ q.2.1 / 4 ∧
    HasSpectralFloor finrank_EM finrank_EN (toEuclideanLin q.1) q.2.1 ∧
    countIn (gramL_isSymmetric (toEuclideanLin q.1)) finrank_EN (Set.Ici q.2.1) ≤ H}
  conclusion := fun q =>
    (∃ bad : ℕ → Set (EuclideanSpace ℝ (Fin N × Fin M)), (∀ n, MeasurableSet (bad n)) ∧
      Tendsto (fun n => stdGaussian (EuclideanSpace ℝ (Fin N × Fin M)) (bad n)) atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → ∀ x ∉ bad n,
        ∀ (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (σ : ℕ → ℝ),
        U * Uᵀ = 1 → V * Vᵀ = 1 → Uᵀ * toEuclideanLin.symm (dataOp q.1 n x) * V = diagData σ →
        Antitone σ → ∀ σmin, 0 < σmin → (∀ k, σmin ≤ σ k) →
        ∀ δ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
          (∀ t, HasDerivAt f (gradField (toEuclideanLin.symm (dataOp q.1 n x)) (f t)) t) →
          rotate U V (f 0) = initState ε →
          HitsThreshold trainLoss q.2.2 (toEuclideanLin.symm (dataOp q.1 n x)) (trajNN f) ∧
            ∀ i j,
              |prodBA (f (scaledHitTimeNN (toEuclideanLin.symm (dataOp q.1 n x)) f q.2.2 : ℝ)) i j -
                toEuclideanLin.symm (trunc finrank_EN (dataOp q.1 n x) (q.2.1 / 2)) i j| < δ) ∧
    Tendsto (scaledTruncationRisk finrank_EN (EuclideanSpace.basisFun (Fin M) ℝ)
        (rrrProtocol q.1) (q.2.1 / 2))
      atTop (𝓝 (ENNReal.ofReal (rankManifoldDim finrank_EN (toEuclideanLin q.1) q.2.1 M N)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun q hq =>
    stopping_rule_end_to_end hq.1 hq.2.1 q.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
      hq.2.2.2.2.2.1 hq.2.2.2.2.2.2

/-! ### First-Class Zero-`sorry` `Problems.OpenClaim`s for RRR RLCT & Watanabe Bayes Separation -/

/-- Euclidean parameter space `(A, B) ∈ ℝ^{H × M} × ℝ^{N × H}` for two-layer reduced-rank
regression, carrying canonical Lebesgue `volume` measure for `Objects.Derived.IsRLCT` and
`Objects.Derived.gibbsPosterior`. -/
abbrev RRRParam (M N H : ℕ) :=
  EuclideanSpace ℝ ((Fin H × Fin M) ⊕ (Fin N × Fin H))

/-- Network product `(B A)_{i j}` evaluated on Euclidean RRR parameters. -/
def rrrProd {M N H : ℕ} (p : RRRParam M N H) (i : Fin N) (j : Fin M) : ℝ :=
  ∑ k : Fin H, p (Sum.inr (i, k)) * p (Sum.inl (k, j))

/-- Exact Gaussian KL divergence `K(A, B) = ½ ‖B A - W₀‖²_F` for reduced-rank regression. -/
def rrrKL {M N H : ℕ} (W₀ : Matrix (Fin N) (Fin M) ℝ) (p : RRRParam M N H) : ℝ :=
  (1 / 2) * ∑ i : Fin N, ∑ j : Fin M, (rrrProd p i j - W₀ i j) ^ 2

/-- Empirical RRR loss `½ ‖B A - Ĉ_n(x)‖²_F` on observation `x` from `rrrProtocol W₀`. -/
def rrrEmpLoss {M N H : ℕ} (W₀ : Matrix (Fin N) (Fin M) ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin N × Fin M)) (p : RRRParam M N H) : ℝ :=
  (1 / 2) * ∑ i : Fin N, ∑ j : Fin M,
    (rrrProd p i j - toEuclideanLin.symm (dataOp W₀ n x) i j) ^ 2

/-- Structured instance `(M, N, H, W₀, s2, φ)` for overparameterized reduced-rank regression
singular-learning-theory open claims. -/
structure RRRRLCTInstance where
  M : ℕ
  N : ℕ
  H : ℕ
  W₀ : Matrix (Fin N) (Fin M) ℝ
  s2 : ℝ
  φ : RRRParam M N H → ℝ

/-- Prior measure `φ(w) dw` on `RRRParam q.M q.N q.H`. -/
def RRRRLCTInstance.priorMeasure (q : RRRRLCTInstance) : Measure (RRRParam q.M q.N q.H) :=
  volume.withDensity (fun p => ENNReal.ofReal (q.φ p))

/-- Canonical Layer 2 Gibbs posterior `π_n(dw | x) ∝ exp(-n L̂_n(w, x)) φ(w) dw` for RRR. -/
def RRRRLCTInstance.posterior (q : RRRRLCTInstance) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin q.N × Fin q.M)) : Measure (RRRParam q.M q.N q.H) :=
  gibbsPosterior (rrrEmpLoss q.W₀ n x) q.priorMeasure (n : ℝ)

/-- Canonical Layer 2 Bayes predictive-mean matrix `E_{w ~ π_n(·|x)}[B A]` for RRR. -/
def RRRRLCTInstance.bayesPredMatrix (q : RRRRLCTInstance) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin q.N × Fin q.M)) (i : Fin q.N) (j : Fin q.M) : ℝ :=
  bayesPredictiveMean (fun p (_ : Unit) => rrrProd p i j) (q.posterior n x) ()

/-- Scaled expected Bayes predictive KL generalization risk `n · E_x [½ ‖Ŵ_Bayes - W₀‖²_F]`. -/
def RRRRLCTInstance.scaledBayesKLRisk (q : RRRRLCTInstance) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((n : ℝ) * (1 / 2) * ∑ i : Fin q.N, ∑ j : Fin q.M,
    (q.bayesPredMatrix n x i j - q.W₀ i j) ^ 2)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin q.N × Fin q.M)))

/-- Admissible region of overparameterized non-full-rank RRR instances (`r < min(M, N, H)`) with
continuous compactly-supported prior positive on the zero-KL variety `{B A = W₀}`. -/
def rrrRLCTRegion : Set RRRRLCTInstance :=
  {q |
    0 < q.s2 ∧
    HasSpectralFloor (finrank_EM (M := q.M)) (finrank_EN (N := q.N)) (toEuclideanLin q.W₀) q.s2 ∧
    countIn (gramL_isSymmetric (toEuclideanLin q.W₀)) (finrank_EN (N := q.N)) (Set.Ici q.s2) < q.M ∧
    countIn (gramL_isSymmetric (toEuclideanLin q.W₀)) (finrank_EN (N := q.N)) (Set.Ici q.s2) < q.N ∧
    countIn (gramL_isSymmetric (toEuclideanLin q.W₀)) (finrank_EN (N := q.N)) (Set.Ici q.s2) < q.H ∧
    Continuous q.φ ∧ HasCompactSupport q.φ ∧ (∀ p, 0 ≤ q.φ p) ∧
    ∃ p₀ : RRRParam q.M q.N q.H, rrrKL q.W₀ p₀ = 0 ∧ 0 < q.φ p₀}

/-- **Kernel-proved Tier-A non-vacuity witness for `rrrRLCTRegion`**: realized at
`M = 1, N = 1, H = 1, W₀ = 0, s2 = 1, φ(p) = max (1 - ‖p‖) 0` (`r = 0 < 1 = min(M, N, H)`). -/
theorem rrrRLCTRegion_witnessed : Witnessed rrrRLCTRegion := by
  let φ₀ : RRRParam 1 1 1 → ℝ := fun p => max (1 - ‖p‖) 0
  let q₀ : RRRRLCTInstance :=
    { M := 1, N := 1, H := 1, W₀ := (0 : Matrix (Fin 1) (Fin 1) ℝ), s2 := 1, φ := φ₀ }
  have heigL : ∀ i : Fin 1,
      (gramL_isSymmetric (toEuclideanLin q₀.W₀)).eigenvalues (finrank_EN (N := 1)) i = 0 := by
    intro i
    have hev := (gramL_isSymmetric (toEuclideanLin q₀.W₀)).apply_eigenvectorBasis
      (finrank_EN (N := 1)) i
    have hval : gramL (toEuclideanLin q₀.W₀)
        ((gramL_isSymmetric (toEuclideanLin q₀.W₀)).eigenvectorBasis (finrank_EN (N := 1)) i) = 0 := by
      simp [q₀, gramL]
    rw [hval] at hev
    have hne := ((gramL_isSymmetric (toEuclideanLin q₀.W₀)).eigenvectorBasis
      (finrank_EN (N := 1))).orthonormal.ne_zero i
    exact (smul_eq_zero.mp hev.symm).resolve_right hne
  have heigR : ∀ i : Fin 1,
      (gramR_isSymmetric (toEuclideanLin q₀.W₀)).eigenvalues (finrank_EM (M := 1)) i = 0 := by
    intro i
    have hev := (gramR_isSymmetric (toEuclideanLin q₀.W₀)).apply_eigenvectorBasis
      (finrank_EM (M := 1)) i
    have hval : gramR (toEuclideanLin q₀.W₀)
        ((gramR_isSymmetric (toEuclideanLin q₀.W₀)).eigenvectorBasis (finrank_EM (M := 1)) i) = 0 := by
      simp [q₀, gramR]
    rw [hval] at hev
    have hne := ((gramR_isSymmetric (toEuclideanLin q₀.W₀)).eigenvectorBasis
      (finrank_EM (M := 1))).orthonormal.ne_zero i
    exact (smul_eq_zero.mp hev.symm).resolve_right hne
  have hcount0 : countIn (gramL_isSymmetric (toEuclideanLin q₀.W₀)) (finrank_EN (N := 1))
      (Set.Ici q₀.s2) = 0 := by
    unfold countIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [heigL i]
    simp [q₀]
  refine ⟨q₀, by norm_num, ⟨fun i _ => heigL i, fun i _ => heigR i⟩,
    by rw [hcount0]; norm_num, by rw [hcount0]; norm_num, by rw [hcount0]; norm_num,
    by dsimp only [q₀, φ₀]; fun_prop, ?_, fun _ => le_max_right _ _, ⟨0, ?_, ?_⟩⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : RRRParam 1 1 1) 1) ?_
    intro p hp
    rw [Function.mem_support] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hp (max_eq_right (by linarith))
  · simp [q₀, rrrKL, rrrProd]
  · simp [q₀, φ₀]

/-- **First-class zero-`sorry` `Problems.OpenClaim` (`S2-GAP-12`)**:
Aoyagi–Watanabe (2005) reduced-rank regression RLCT separation.
For any overparameterized RRR instance with `r < min(M, N, H)` and continuous compactly-supported
prior positive on `{B A = W₀}`, the true analytic RLCT `λ` (`Objects.Derived.IsRLCT`) of
`rrrKL W₀ = ½ ‖B A - W₀‖²_F` exists and satisfies `r (M + N - r) / 2 + 1 / 2 ≤ λ`, strictly
exceeding the gradient-descent plateau asymptotic KL risk `r (M + N - r) / 2` by at least `1 / 2`. -/
def openClaim_aoyagiWatanabe_rrrRLCT : OpenClaim RRRRLCTInstance where
  id := "singular:aoyagi-watanabe-rrr-rlct-separation"
  region := rrrRLCTRegion
  conclusion := fun q =>
    ∃ lam : ℝ,
      IsRLCT (rrrKL q.W₀) q.φ volume lam ∧
      rankManifoldDim (finrank_EN (N := q.N)) (toEuclideanLin q.W₀) q.s2 q.M q.N / 2 + 1 / 2 ≤ lam
  family := .landscape
  signature :=
    { observable := .landscapeGeometry
      operator := .valueBound
      quantifier := .deterministic
      modality := .lower }
  nonvacuous := rrrRLCTRegion_witnessed
  description :=
    "Aoyagi–Watanabe (2005) RLCT lower bound for overparameterized reduced-rank regression " ++
    "(r < min(M, N, H)): the true Objects.Derived.IsRLCT λ of ½‖BA - W₀‖²_F satisfies " ++
    "λ ≥ r(M + N - r)/2 + 1/2, strictly exceeding the GD plateau asymptotic KL risk r(M + N - r)/2."

/-- **First-class zero-`sorry` `Problems.OpenClaim` (`S2-GAP-12`)**:
Watanabe (2009) asymptotic Bayes predictive-mean KL risk separation over the gradient-descent
plateau for overparameterized reduced-rank regression (`r < min(M, N, H)`): the limiting scaled
expected KL risk of `Objects.Derived.bayesPredictiveMean` under `Objects.Derived.gibbsPosterior`
strictly exceeds the proved GD-plateau asymptotic KL risk `r (M + N - r) / 2` by at least `1 / 2`. -/
def openClaim_watanabe_rrrBayesSeparation : OpenClaim RRRRLCTInstance where
  id := "singular:watanabe-rrr-bayes-vs-plateau-separation"
  region := rrrRLCTRegion
  conclusion := fun q =>
    ∃ G_bayes : ℝ,
      Tendsto q.scaledBayesKLRisk atTop (𝓝 (ENNReal.ofReal G_bayes)) ∧
      rankManifoldDim (finrank_EN (N := q.N)) (toEuclideanLin q.W₀) q.s2 q.M q.N / 2 + 1 / 2 ≤
        G_bayes
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .pairedSeparation
      quantifier := .asymptotic
      modality := .separation }
  nonvacuous := rrrRLCTRegion_witnessed
  description :=
    "Watanabe (2009) asymptotic Bayes-risk separation for overparameterized reduced-rank " ++
    "regression (r < min(M, N, H)): the limiting scaled Bayes predictive-mean KL risk " ++
    "n · E[½‖Ŵ_Bayes - W₀‖²_F] under Objects.Derived.gibbsPosterior exceeds the proved " ++
    "GD plateau asymptotic KL risk r(M + N - r)/2 by at least 1/2."

end OpenTheory.Theorems.Generalization.PlateauEndToEnd
