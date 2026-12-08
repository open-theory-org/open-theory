import Foundations.LinearAlgebra.Perturbation
import Foundations.Probability.GaussianQuadratic
import Objects.Protocol
import Objects.Setup
import Assumptions.Lattice
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance

/-!
# Asymptotic Risk of the Truncated-SVD Estimator under Gaussian Noise (`Theorems/Generalization/TruncationRisk.lean`)

Layer 5 (`Theorems.Generalization.TruncationRisk`) grounds the asymptotic Hilbert–Schmidt risk
limit of hard-thresholded SVD under general linear Gaussian matrix noise directly onto Layer 1–4
types:
- `Objects.Protocol.GaussianMatrixProtocol` (`Ĉ_n(x) = W + n^{-1/2} Φ(x)`, `x ~ stdGaussian G`);
- `Foundations.LinearAlgebra.Perturbation` (`second_order_bound`, Davis–Kahan spectral bounds);
- `Foundations.Probability.GaussianQuadratic` (Fernique polynomial moments & Gaussian trace);
- `Problems.{TheoremFamily, AsymptoticExact, Dominates, StrictlyDominates}`.

Main results:
- `remainder_bound`: deterministic second-order remainder `hs(s(trunc C - W) - P_T(s D)) ≤ K(h)/s`;
- `tendsto_risk_protocol` / `tendsto_risk`: for any `p : GaussianMatrixProtocol E F G` whose
  signal `p.signal` has spectral gap `s2 > τ > 0`,
  `n · E ‖trunc τ (p.obsOp n x) - p.signal‖²_HS → ∑ₐ ‖P_T(p.noiseMap (g a))‖²_HS`;
- `truncationRisk_theoremFamily` & `fixedNoiseTruncationRisk_theoremFamily`: first-class
  `Problems.TheoremFamily` exports, with kernel-proved `truncationRisk_dominates_fixedNoise`
  (dominance over any fixed-noise specialization `Φ₀`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open OpenTheory.HilbertSchmidt OpenTheory.RankTruncation OpenTheory.Perturbation
open OpenTheory.Objects OpenTheory.Assumptions.Lattice OpenTheory.Problems

namespace OpenTheory.Theorems.Generalization.TruncationRisk

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {m p : ℕ} (hE : Module.finrank ℝ E = m) (hF : Module.finrank ℝ F = p)
variable {ι : Type*} [Fintype ι]

/-- Hard-thresholded SVD: keep the singular directions of `C` with `σ² ≥ τ`. -/
def trunc (C : E →ₗ[ℝ] F) (τ : ℝ) : E →ₗ[ℝ] F := Ptop hF C τ ∘ₗ C

/-- Projection onto the tangent space at `W` of the manifold of matrices of rank `rank W`. -/
def tangent (W : E →ₗ[ℝ] F) (s2 : ℝ) (D : E →ₗ[ℝ] F) : E →ₗ[ℝ] F :=
  D - Pbot hF W s2 ∘ₗ D ∘ₗ Qbot hE W s2

/-- Spectral-floor regularity on `W`: every nonzero eigenvalue of `W Wᵀ` and `Wᵀ W` is at least
`s2`. -/
def HasSpectralFloor (W : E →ₗ[ℝ] F) (s2 : ℝ) : Prop :=
  (∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
    (gramL_isSymmetric W).eigenvalues hF i = 0) ∧
  (∀ i, (gramR_isSymmetric W).eigenvalues hE i ∉ Set.Ici s2 →
    (gramR_isSymmetric W).eigenvalues hE i = 0)

theorem tangent_smul (W : E →ₗ[ℝ] F) (s2 c : ℝ) (D : E →ₗ[ℝ] F) :
    tangent hE hF W s2 (c • D) = c • tangent hE hF W s2 D := by
  ext x; simp [tangent, smul_sub]

theorem tangent_add (W : E →ₗ[ℝ] F) (s2 : ℝ) (D D' : E →ₗ[ℝ] F) :
    tangent hE hF W s2 (D + D') = tangent hE hF W s2 D + tangent hE hF W s2 D' := by
  ext x; simp only [tangent, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    map_add]; abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hs_smul (b : OrthonormalBasis ι ℝ E) (c : ℝ) (T : E →ₗ[ℝ] F) :
    hs b (c • T) = |c| * hs b T := by
  rw [hs, hs, show cols b (c • T) = c • cols b T from rfl, norm_smul, Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hs_le_add_sub (b : OrthonormalBasis ι ℝ E) (T U : E →ₗ[ℝ] F) :
    hs b T ≤ hs b U + hs b (T - U) := by
  simpa using hs_add_le b U (T - U)

theorem hs_tangent_le (b : OrthonormalBasis ι ℝ E) (W : E →ₗ[ℝ] F) (s2 : ℝ) (D : E →ₗ[ℝ] F) :
    hs b (tangent hE hF W s2 D) ≤ 2 * hs b D := by
  have h1 := hs_comp_left_le b (Pbot hF W s2) (D ∘ₗ Qbot hE W s2)
  have h2 := hs_comp_right_le b (stdOrthonormalBasis ℝ F) D (Qbot hE W s2)
  have p1 : opn (Pbot hF W s2) ≤ 1 := opn_spectralProjection_le (gramL_isSymmetric W) hF _
  have p2 : opn (Qbot hE W s2) ≤ 1 := opn_spectralProjection_le (gramR_isSymmetric W) hE _
  have h3 : hs b (Pbot hF W s2 ∘ₗ D ∘ₗ Qbot hE W s2) ≤ hs b D := by
    calc _ ≤ opn (Pbot hF W s2) * hs b (D ∘ₗ Qbot hE W s2) := h1
      _ ≤ 1 * (hs b D * 1) := mul_le_mul p1 (h2.trans (mul_le_mul_of_nonneg_left p2
          (hs_nonneg _ _))) (hs_nonneg _ _) zero_le_one
      _ = hs b D := by ring
  have := hs_sub_le b D (Pbot hF W s2 ∘ₗ D ∘ₗ Qbot hE W s2)
  rw [tangent]; linarith

/-- `|e - a| ≤ ε` implies `|e² - a²| ≤ ε (2a + ε)`. -/
theorem abs_sq_sub_sq_le {e a ε : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (h : |e - a| ≤ ε) :
    |e ^ 2 - a ^ 2| ≤ ε * (2 * a + ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  rw [abs_le] at h
  rw [show e ^ 2 - a ^ 2 = (e - a) * (e + a) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ e + a)]
  exact mul_le_mul (abs_le.2 h) (by linarith) (by linarith) hε

/-- Parameters `(opW, hsW, gap, thresh)` governing the second-order SVD perturbation remainder. -/
structure RemainderSpec where
  opW : ℝ
  hsW : ℝ
  gap : ℝ
  thresh : ℝ

/-- Polynomial remainder envelope function `h ↦ K(h)` for second-order SVD perturbation. -/
def remPoly (spec : RemainderSpec) : ℝ → ℝ :=
  fun h => (h * (2 * spec.opW + h)) ^ 2 * (spec.hsW / spec.gap ^ 2) +
    2 * (h * (2 * spec.opW + h)) * h * (1 / spec.gap + 1 / spec.thresh)

theorem remPoly_nonneg {spec : RemainderSpec} {h : ℝ} (hw : 0 ≤ spec.opW) (hW : 0 ≤ spec.hsW)
    (hδ : 0 < spec.gap) (hτ : 0 < spec.thresh) (hh : 0 ≤ h) : 0 ≤ remPoly spec h := by
  unfold remPoly
  have : 0 ≤ 1 / spec.gap + 1 / spec.thresh := by positivity
  positivity

/-- The scalar part of the second-order remainder estimate. -/
theorem scalar_bound (spec : RemainderSpec) {s v h a b : ℝ} (hs1 : 1 ≤ s) (hv : 0 ≤ v)
    (hvh : v ≤ h / s) (hw : 0 ≤ spec.opW) (hW : 0 ≤ spec.hsW) (hδ : 0 < spec.gap)
    (hτ : 0 < spec.thresh) (ha0 : 0 ≤ a) (ha : a ≤ v * (2 * spec.opW + v)) (hb0 : 0 ≤ b)
    (hb : b ≤ v * (2 * spec.opW + v)) :
    s * (a / spec.gap * (b / spec.gap) * spec.hsW +
        (a / spec.gap + a / spec.thresh + (b / spec.gap + b / spec.thresh)) * v) ≤
      remPoly spec h / s := by
  have hs0 : 0 < s := by linarith
  have hh : 0 ≤ h := by
    have := mul_nonneg (hv.trans hvh) hs0.le
    rwa [div_mul_cancel₀ _ hs0.ne'] at this
  have hvh' : v ≤ h := hvh.trans (div_le_self hh hs1)
  set A := h * (2 * spec.opW + h) / s
  have hA : v * (2 * spec.opW + v) ≤ A := by
    rw [show A = h / s * (2 * spec.opW + h) by ring]
    exact mul_le_mul hvh (by linarith) (by linarith) (div_nonneg hh hs0.le)
  have hA0 : 0 ≤ A := by positivity
  have e1 : a * b ≤ A * A := mul_le_mul (ha.trans hA) (hb.trans hA) hb0 hA0
  have e2 : (a + b) * v ≤ (2 * A) * (h / s) := mul_le_mul (by linarith) hvh hv (by linarith)
  have hα : 0 ≤ spec.hsW / spec.gap ^ 2 := div_nonneg hW (sq_nonneg _)
  have hβ : 0 ≤ 1 / spec.gap + 1 / spec.thresh := by positivity
  calc s * (a / spec.gap * (b / spec.gap) * spec.hsW +
          (a / spec.gap + a / spec.thresh + (b / spec.gap + b / spec.thresh)) * v)
      = s * ((a * b) * (spec.hsW / spec.gap ^ 2) +
          ((a + b) * v) * (1 / spec.gap + 1 / spec.thresh)) := by ring
    _ ≤ s * ((A * A) * (spec.hsW / spec.gap ^ 2) +
          ((2 * A) * (h / s)) * (1 / spec.gap + 1 / spec.thresh)) := by gcongr
    _ = remPoly spec h / s := by
        simp only [remPoly, A]; field_simp

/-- **Deterministic second-order remainder.** For `C = W + D`, `s ≥ 1` and `hs(s D) ≤ h`,
`hs(s (trunc C - W) - P_T(s D)) ≤ remPoly ⟨opn W, hs W, s2 - τ, τ⟩ h / s`. -/
theorem remainder_bound (b : OrthonormalBasis ι ℝ E) {W D : E →ₗ[ℝ] F} {s2 τ s h : ℝ}
    (hτ : 0 < τ) (hτs : τ < s2)
    (hWL : ∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
      (gramL_isSymmetric W).eigenvalues hF i = 0)
    (hWR : ∀ i, (gramR_isSymmetric W).eigenvalues hE i ∉ Set.Ici s2 →
      (gramR_isSymmetric W).eigenvalues hE i = 0)
    (hs1 : 1 ≤ s) (hD : hs b (s • D) ≤ h) :
    hs b (s • (trunc hF (W + D) τ - W) - tangent hE hF W s2 (s • D)) ≤
      remPoly ⟨opn W, hs b W, s2 - τ, τ⟩ h / s := by
  have hs0 : 0 < s := by linarith
  have key := second_order_bound hE hF b (stdOrthonormalBasis ℝ F) (C := W + D) (W := W)
    hτ hτs hWL hWR
  rw [add_sub_cancel_left] at key
  have e : s • (trunc hF (W + D) τ - W) - tangent hE hF W s2 (s • D) =
      s • (Ptop hF (W + D) τ ∘ₗ (W + D) - W - (D - Pbot hF W s2 ∘ₗ D ∘ₗ Qbot hE W s2)) := by
    rw [tangent_smul, ← smul_sub]; rfl
  rw [e, hs_smul, abs_of_pos hs0]
  set v := hs b D
  have hv : 0 ≤ v := hs_nonneg _ _
  have hvh : v ≤ h / s := by
    rw [le_div_iff₀ hs0, mul_comm]; rwa [hs_smul, abs_of_pos hs0] at hD
  have hop : opn D ≤ v := opNorm_le_hs b D
  have hw := opn_nonneg W
  have hgl : opn (gramL W - gramL (W + D)) ≤ v * (2 * opn W + v) := by
    rw [opn_sub_comm]
    have := opn_gramL_sub_le (W + D) W
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul hop (by linarith) (by linarith [opn_nonneg D]) hv)
  have hgr : opn (gramR W - gramR (W + D)) ≤ v * (2 * opn W + v) := by
    rw [opn_sub_comm]
    have := opn_gramR_sub_le (W + D) W
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul hop (by linarith) (by linarith [opn_nonneg D]) hv)
  calc s * hs b (Ptop hF (W + D) τ ∘ₗ (W + D) - W - (D - Pbot hF W s2 ∘ₗ D ∘ₗ Qbot hE W s2))
      ≤ s * (opn (gramL W - gramL (W + D)) / (s2 - τ) *
          (opn (gramR W - gramR (W + D)) / (s2 - τ)) * hs b W +
        (opn (gramL W - gramL (W + D)) / (s2 - τ) + opn (gramL W - gramL (W + D)) / τ +
          (opn (gramR W - gramR (W + D)) / (s2 - τ) + opn (gramR W - gramR (W + D)) / τ)) * v) :=
        mul_le_mul_of_nonneg_left key hs0.le
    _ ≤ _ := scalar_bound ⟨opn W, hs b W, s2 - τ, τ⟩ hs1 hv hvh hw (hs_nonneg _ _) (by linarith) hτ
        (opn_nonneg _) hgl (opn_nonneg _) hgr

/-- Polynomial envelope: `K(cρ) (4cρ + K(cρ)) ≤ K(c) (4c + K(c)) ρ⁸` for `ρ ≥ 1`. -/
theorem envelope_le (spec : RemainderSpec) {c ρ : ℝ} (hw : 0 ≤ spec.opW) (hW : 0 ≤ spec.hsW)
    (hδ : 0 < spec.gap) (hτ : 0 < spec.thresh) (hc : 0 ≤ c) (hρ : 1 ≤ ρ) :
    remPoly spec (c * ρ) * (4 * (c * ρ) + remPoly spec (c * ρ)) ≤
      remPoly spec c * (4 * c + remPoly spec c) * ρ ^ 8 := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hα : 0 ≤ spec.hsW / spec.gap ^ 2 := div_nonneg hW (sq_nonneg _)
  have hβ : 0 ≤ 1 / spec.gap + 1 / spec.thresh := by positivity
  have r2 : ρ ≤ ρ ^ 2 := by nlinarith
  have r34 : ρ ^ 3 ≤ ρ ^ 4 := pow_le_pow_right₀ hρ (by norm_num)
  have r14 : ρ ≤ ρ ^ 4 := by
    calc ρ = ρ ^ 1 := (pow_one ρ).symm
      _ ≤ ρ ^ 4 := pow_le_pow_right₀ hρ (by norm_num)
  set U := c * (2 * spec.opW + c)
  have hU : 0 ≤ U := by positivity
  have hu : c * ρ * (2 * spec.opW + c * ρ) ≤ U * ρ ^ 2 := by
    have := mul_nonneg (mul_nonneg hw hc) (by linarith : 0 ≤ ρ ^ 2 - ρ)
    simp only [U]; nlinarith
  have hu0 : 0 ≤ c * ρ * (2 * spec.opW + c * ρ) := by positivity
  have hK : remPoly spec (c * ρ) ≤ remPoly spec c * ρ ^ 4 := by
    simp only [remPoly]
    have e1 : (c * ρ * (2 * spec.opW + c * ρ)) ^ 2 ≤ U ^ 2 * ρ ^ 4 := by
      calc _ ≤ (U * ρ ^ 2) ^ 2 := pow_le_pow_left₀ hu0 hu 2
        _ = U ^ 2 * ρ ^ 4 := by ring
    have e2 : c * ρ * (2 * spec.opW + c * ρ) * (c * ρ) ≤ U * c * ρ ^ 4 := by
      calc _ ≤ U * ρ ^ 2 * (c * ρ) := mul_le_mul_of_nonneg_right hu (by positivity)
        _ = U * c * ρ ^ 3 := by ring
        _ ≤ U * c * ρ ^ 4 := mul_le_mul_of_nonneg_left r34 (by positivity)
    calc (c * ρ * (2 * spec.opW + c * ρ)) ^ 2 * (spec.hsW / spec.gap ^ 2) +
          2 * (c * ρ * (2 * spec.opW + c * ρ)) * (c * ρ) * (1 / spec.gap + 1 / spec.thresh)
        = (c * ρ * (2 * spec.opW + c * ρ)) ^ 2 * (spec.hsW / spec.gap ^ 2) +
          2 * (c * ρ * (2 * spec.opW + c * ρ) * (c * ρ)) * (1 / spec.gap + 1 / spec.thresh) := by
          ring
      _ ≤ U ^ 2 * ρ ^ 4 * (spec.hsW / spec.gap ^ 2) +
          2 * (U * c * ρ ^ 4) * (1 / spec.gap + 1 / spec.thresh) := by gcongr
      _ = _ := by simp only [U]; ring
  have hK0 : 0 ≤ remPoly spec (c * ρ) := remPoly_nonneg hw hW hδ hτ (by positivity)
  have hK1 : 0 ≤ remPoly spec c := remPoly_nonneg hw hW hδ hτ hc
  calc remPoly spec (c * ρ) * (4 * (c * ρ) + remPoly spec (c * ρ))
      ≤ (remPoly spec c * ρ ^ 4) * (4 * c * ρ ^ 4 + remPoly spec c * ρ ^ 4) := by
        apply mul_le_mul hK _ (by positivity) (by positivity)
        have : 4 * (c * ρ) ≤ 4 * c * ρ ^ 4 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r14 hc)
            (by norm_num)
        linarith
    _ = _ := by ring

section GaussianProtocol

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- `x ↦ Φ(x) y`. -/
def evalMap (Φ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) (y : E) : G →ₗ[ℝ] F where
  toFun x := Φ x y
  map_add' x x' := by simp
  map_smul' c x := by simp

/-- `x ↦ P_T(Φ x) y`. -/
def tangentEval (W : E →ₗ[ℝ] F) (s2 : ℝ) (Φ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) (y : E) : G →ₗ[ℝ] F where
  toFun x := tangent hE hF W s2 (Φ x) y
  map_add' x x' := by simp [tangent_add]
  map_smul' c x := by simp [tangent_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace G] [BorelSpace G] in
theorem exists_hs_le (b : OrthonormalBasis ι ℝ E) (Φ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) :
    ∃ c, 0 ≤ c ∧ ∀ x, hs b (Φ x) ≤ c * ‖x‖ := by
  refine ⟨Real.sqrt (∑ i, opn (evalMap Φ (b i)) ^ 2), Real.sqrt_nonneg _, fun x => ?_⟩
  rw [← sq_le_sq₀ (hs_nonneg _ _) (by positivity), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), hs_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le (evalMap Φ (b i)) x) 2

/-- Scaled expected HS estimation risk `n · E ‖trunc τ (Ĉ_n) - W‖²_HS` of a
`GaussianMatrixProtocol` in `ℝ≥0∞`. -/
def scaledTruncationRisk (b : OrthonormalBasis ι ℝ E) (proto : GaussianMatrixProtocol E F G)
    (τ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (n * hs b (trunc hF (proto.obsOp n x) τ - proto.signal) ^ 2) ∂proto.noiseLaw

/-- Asymptotic tangent-space risk limit `∑ₐ ‖P_T(Φ (g a))‖²_HS` of a `GaussianMatrixProtocol`. -/
def tangentRiskLimit (b : OrthonormalBasis ι ℝ E) {α : Type*} [Fintype α]
    (g : OrthonormalBasis α ℝ G) (proto : GaussianMatrixProtocol E F G) (s2 : ℝ) : ℝ :=
  ∑ a, hs b (tangent hE hF proto.signal s2 (proto.noiseMap (g a))) ^ 2

/-- **Asymptotic risk of the truncated SVD on `GaussianMatrixProtocol`.**
For any `proto : GaussianMatrixProtocol E F G` (`Ĉ_n(x) = W + n^{-1/2} Φ(x)`, `x ~ stdGaussian G`)
with spectral floor `s2 > τ > 0`,
`n · E ‖trunc τ (proto.obsOp n x) - proto.signal‖²_HS → ∑ₐ ‖P_T(proto.noiseMap (g a))‖²_HS`. -/
theorem tendsto_risk_protocol (b : OrthonormalBasis ι ℝ E) {α : Type*} [Fintype α]
    (g : OrthonormalBasis α ℝ G) (proto : GaussianMatrixProtocol E F G) {s2 τ : ℝ}
    (hτ : 0 < τ) (hτs : τ < s2) (hfloor : HasSpectralFloor hE hF proto.signal s2) :
    Tendsto (scaledTruncationRisk hF b proto τ) atTop
      (𝓝 (ENNReal.ofReal (tangentRiskLimit hE hF b g proto s2))) := by
  set W := proto.signal
  set Φ := proto.noiseMap
  obtain ⟨hWL, hWR⟩ := hfloor
  obtain ⟨c, hc0, hc⟩ := exists_hs_le b Φ
  have hδ : 0 < s2 - τ := by linarith
  set spec : RemainderSpec := ⟨opn W, hs b W, s2 - τ, τ⟩
  set K1 := remPoly spec c
  set M := K1 * (4 * c + K1)
  set A : G → ℝ := fun x => ∑ i, ‖tangentEval hE hF W s2 Φ (b i) x‖ ^ 2
  set Env : G → ℝ := fun x => M * (1 + ‖x‖) ^ 8
  have hA : ∀ x, A x = hs b (tangent hE hF W s2 (Φ x)) ^ 2 := fun x => by rw [hs_sq]; rfl
  have hA0 : ∀ x, 0 ≤ A x := fun x => by rw [hA]; positivity
  have hM : 0 ≤ M := mul_nonneg (remPoly_nonneg (spec := spec) (opn_nonneg _) (hs_nonneg _ _) hδ hτ hc0)
    (add_nonneg (by positivity) (remPoly_nonneg (spec := spec) (opn_nonneg _) (hs_nonneg _ _) hδ hτ hc0))
  have hEnv0 : ∀ x, 0 ≤ Env x := fun x => by positivity
  have Ameas : Measurable A := by
    refine (continuous_finsetSum _ fun i _ => ?_).measurable
    exact ((tangentEval hE hF W s2 Φ (b i)).continuous_of_finiteDimensional.norm.pow 2)
  have Envmeas : Measurable Env := by fun_prop
  have Aint : Integrable A (stdGaussian G) :=
    integrable_finsetSum _ fun i _ => GaussianQuadratic.integrable_norm_sq_map _
  have Envint : Integrable Env (stdGaussian G) :=
    (GaussianQuadratic.integrable_one_add_norm_pow 8).const_mul M
  have point : ∀ n : ℕ, 1 ≤ n → ∀ x : G,
      |n * hs b (trunc hF (W + (Real.sqrt n)⁻¹ • Φ x) τ - W) ^ 2 - A x| ≤
        (Real.sqrt n)⁻¹ * Env x := by
    intro n hn x
    set s := Real.sqrt n
    have hs1 : 1 ≤ s := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hs0 : 0 < s := by linarith
    set h := c * (1 + ‖x‖)
    have hsD : s • ((Real.sqrt n)⁻¹ • Φ x) = Φ x := by
      rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    have hΦh : hs b (Φ x) ≤ h := (hc x).trans (mul_le_mul_of_nonneg_left (by linarith) hc0)
    have rb := remainder_bound hE hF b hτ hτs hWL hWR hs1 (D := s⁻¹ • Φ x)
      (h := h) (by rw [hsD]; exact hΦh)
    rw [hsD] at rb
    set T := trunc hF (W + s⁻¹ • Φ x) τ - W
    set K := remPoly spec h
    have hK0 : 0 ≤ K := remPoly_nonneg (spec := spec) (opn_nonneg _) (hs_nonneg _ _) hδ hτ (by positivity)
    have hdiff : |hs b (s • T) - hs b (tangent hE hF W s2 (Φ x))| ≤ K / s := by
      rw [abs_le]
      have h1 := hs_le_add_sub b (s • T) (tangent hE hF W s2 (Φ x))
      have h2 := hs_le_add_sub b (tangent hE hF W s2 (Φ x)) (s • T)
      have h3 : hs b (tangent hE hF W s2 (Φ x) - s • T) = hs b (s • T - tangent hE hF W s2 (Φ x)) := by
        rw [← hs_neg, neg_sub]
      rw [h3] at h2
      constructor <;> linarith
    have hsq := abs_sq_sub_sq_le (hs_nonneg _ _) (hs_nonneg _ _) hdiff
    rw [hs_smul, abs_of_pos hs0, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← hA] at hsq
    have ha2 : hs b (tangent hE hF W s2 (Φ x)) ≤ 2 * h :=
      (hs_tangent_le hE hF b W s2 (Φ x)).trans (by linarith)
    have hKs : K / s ≤ K := div_le_self hK0 hs1
    have henv := envelope_le spec (opn_nonneg W) (hs_nonneg b W) hδ hτ hc0
      (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)
    calc _ ≤ K / s * (2 * hs b (tangent hE hF W s2 (Φ x)) + K / s) := hsq
      _ ≤ K / s * (4 * h + K) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hK0 hs0.le); linarith
      _ = s⁻¹ * (K * (4 * h + K)) := by ring
      _ ≤ s⁻¹ * Env x := mul_le_mul_of_nonneg_left henv (inv_nonneg.2 hs0.le)
  set L := ∫⁻ x, ENNReal.ofReal (A x) ∂(stdGaussian G)
  set I := ∫⁻ x, ENNReal.ofReal (Env x) ∂(stdGaussian G)
  have hI : I ≠ ⊤ := (Envint.lintegral_lt_top).ne
  have hL : L ≠ ⊤ := (Aint.lintegral_lt_top).ne
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    exact tendsto_inv_atTop_zero.comp
      ((Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop)
  have hrI : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n)⁻¹ * I) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hr (Or.inr hI)
  have upper : ∀ᶠ n : ℕ in atTop, ∫⁻ x, ENNReal.ofReal
      (n * hs b (trunc hF (W + (Real.sqrt n)⁻¹ • Φ x) τ - W) ^ 2) ∂(stdGaussian G) ≤
        L + ENNReal.ofReal (Real.sqrt n)⁻¹ * I := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← lintegral_const_mul _ Envmeas.ennreal_ofReal,
      ← lintegral_add_left Ameas.ennreal_ofReal]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_add (hA0 x) (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hEnv0 x))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := point n hn x
    rw [abs_le] at this; linarith
  have lower : ∀ᶠ n : ℕ in atTop, L - ENNReal.ofReal (Real.sqrt n)⁻¹ * I ≤
      ∫⁻ x, ENNReal.ofReal
        (n * hs b (trunc hF (W + (Real.sqrt n)⁻¹ • Φ x) τ - W) ^ 2) ∂(stdGaussian G) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [tsub_le_iff_right, ← lintegral_const_mul _ Envmeas.ennreal_ofReal,
      ← lintegral_add_right _ (Envmeas.ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have := point n hn x
    rw [abs_le] at this; linarith
  have hlim : L = ENNReal.ofReal (tangentRiskLimit hE hF b g proto s2) := by
    change ∫⁻ x, ENNReal.ofReal (A x) ∂(stdGaussian G) = _
    rw [← ofReal_integral_eq_lintegral_ofReal Aint (Filter.Eventually.of_forall hA0)]
    congr 1
    simp only [A, tangentRiskLimit]
    rw [integral_finsetSum _ fun i _ => GaussianQuadratic.integrable_norm_sq_map _]
    simp_rw [GaussianQuadratic.integral_norm_sq_map g, hs_sq]
    exact Finset.sum_comm
  change Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
      (n * hs b (trunc hF (W + (Real.sqrt n)⁻¹ • Φ x) τ - W) ^ 2) ∂(stdGaussian G))
    atTop (𝓝 (ENNReal.ofReal (tangentRiskLimit hE hF b g proto s2)))
  rw [← hlim]
  have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := L)) hrI (Or.inl hL)
  have h2 := (tendsto_const_nhds (x := L)).add hrI
  rw [tsub_zero] at h1; rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 lower upper

/-- Explicit `(Φ, W)` form of `tendsto_risk_protocol`. -/
theorem tendsto_risk (b : OrthonormalBasis ι ℝ E) {α : Type*} [Fintype α]
    (g : OrthonormalBasis α ℝ G) (Φ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) {W : E →ₗ[ℝ] F} {s2 τ : ℝ}
    (hτ : 0 < τ) (hτs : τ < s2)
    (hWL : ∀ i, (gramL_isSymmetric W).eigenvalues hF i ∉ Set.Ici s2 →
      (gramL_isSymmetric W).eigenvalues hF i = 0)
    (hWR : ∀ i, (gramR_isSymmetric W).eigenvalues hE i ∉ Set.Ici s2 →
      (gramR_isSymmetric W).eigenvalues hE i = 0) :
    Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
        (n * hs b (trunc hF (W + (Real.sqrt n)⁻¹ • Φ x) τ - W) ^ 2) ∂(stdGaussian G))
      atTop (𝓝 (ENNReal.ofReal (∑ a, hs b (tangent hE hF W s2 (Φ (g a))) ^ 2))) :=
  tendsto_risk_protocol hE hF b g ⟨W, Φ⟩ hτ hτs ⟨hWL, hWR⟩

/-! ### First-Class `Problems.TheoremFamily` Exports & Fixed-Noise Dominance -/

/-- Asymptotic exact population-risk signature for truncated-SVD scaling limits. -/
def truncationRiskSignature : GuaranteeSignature where
  observable := .populationRisk
  operator := .limitEndpoint
  quantifier := .asymptotic
  modality := .exact

/-- General `Problems.TheoremFamily` for truncated-SVD asymptotic risk over arbitrary linear
Gaussian noise maps `Φ` on `GaussianMatrixProtocol E F G`. -/
def truncationRisk_theoremFamily (b : OrthonormalBasis ι ℝ E) {α : Type*} [Fintype α]
    (g : OrthonormalBasis α ℝ G) :
    TheoremFamily (GaussianMatrixProtocol E F G × ℝ × ℝ) where
  region := {q | 0 < q.2.2 ∧ q.2.2 < q.2.1 ∧ HasSpectralFloor hE hF q.1.signal q.2.1}
  conclusion := fun q =>
    Tendsto (scaledTruncationRisk hF b q.1 q.2.2) atTop
      (𝓝 (ENNReal.ofReal (tangentRiskLimit hE hF b g q.1 q.2.1)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun q hq => tendsto_risk_protocol hE hF b g q.1 hq.1 hq.2.1 hq.2.2

/-- Specialization of `truncationRisk_theoremFamily` to a single fixed noise map `Φ₀`. -/
def fixedNoiseTruncationRisk_theoremFamily (b : OrthonormalBasis ι ℝ E) {α : Type*} [Fintype α]
    (g : OrthonormalBasis α ℝ G) (Φ₀ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) :
    TheoremFamily (GaussianMatrixProtocol E F G × ℝ × ℝ) where
  region := {q | q.1.noiseMap = Φ₀ ∧ 0 < q.2.2 ∧ q.2.2 < q.2.1 ∧
    HasSpectralFloor hE hF q.1.signal q.2.1}
  conclusion := fun q =>
    Tendsto (scaledTruncationRisk hF b q.1 q.2.2) atTop
      (𝓝 (ENNReal.ofReal (tangentRiskLimit hE hF b g q.1 q.2.1)))
  family := .generalization
  signature := truncationRiskSignature
  proved := fun q hq => tendsto_risk_protocol hE hF b g q.1 hq.2.1 hq.2.2.1 hq.2.2.2

/-- **Kernel-checked Dominance on noise generality `Φ`**: general `truncationRisk_theoremFamily`
dominates every fixed-noise specialization `fixedNoiseTruncationRisk_theoremFamily Φ₀`. -/
theorem truncationRisk_dominates_fixedNoise (b : OrthonormalBasis ι ℝ E) {α : Type*} [Fintype α]
    (g : OrthonormalBasis α ℝ G) (Φ₀ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) :
    Dominates (truncationRisk_theoremFamily hE hF b g).toClaimSpec
      (fixedNoiseTruncationRisk_theoremFamily hE hF b g Φ₀).toClaimSpec :=
  ⟨fun _ hq => hq.2, fun _ _ h => h⟩

/-- **Kernel-checked Strict Dominance on noise generality `Φ`**: whenever there exists a noise map
`Φ₁ ≠ Φ₀`, general `truncationRisk_theoremFamily` strictly dominates the fixed-noise slice
(witnessed at `W = 0, s2 = 1, τ = 1/2`). -/
theorem truncationRisk_strictlyDominates_fixedNoise (b : OrthonormalBasis ι ℝ E) {α : Type*}
    [Fintype α] (g : OrthonormalBasis α ℝ G) (Φ₀ Φ₁ : G →ₗ[ℝ] (E →ₗ[ℝ] F)) (hne : Φ₁ ≠ Φ₀) :
    StrictlyDominates (truncationRisk_theoremFamily hE hF b g).toClaimSpec
      (fixedNoiseTruncationRisk_theoremFamily hE hF b g Φ₀).toClaimSpec := by
  refine ⟨truncationRisk_dominates_fixedNoise hE hF b g Φ₀, fun hrev => ?_⟩
  let q : GaussianMatrixProtocol E F G × ℝ × ℝ := (⟨0, Φ₁⟩, 1, 1 / 2)
  have hq : q ∈ (truncationRisk_theoremFamily hE hF b g).region := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro i _
      have hev := (gramL_isSymmetric (0 : E →ₗ[ℝ] F)).apply_eigenvectorBasis hF i
      have hval : gramL (0 : E →ₗ[ℝ] F)
          ((gramL_isSymmetric (0 : E →ₗ[ℝ] F)).eigenvectorBasis hF i) = 0 := by
        simp [gramL]
      rw [hval] at hev
      have hne_v : (gramL_isSymmetric (0 : E →ₗ[ℝ] F)).eigenvectorBasis hF i ≠ 0 :=
        ((gramL_isSymmetric (0 : E →ₗ[ℝ] F)).eigenvectorBasis hF).orthonormal.ne_zero i
      exact (smul_eq_zero.mp hev.symm).resolve_right hne_v
    · intro i _
      have hev := (gramR_isSymmetric (0 : E →ₗ[ℝ] F)).apply_eigenvectorBasis hE i
      have hval : gramR (0 : E →ₗ[ℝ] F)
          ((gramR_isSymmetric (0 : E →ₗ[ℝ] F)).eigenvectorBasis hE i) = 0 := by
        simp [gramR]
      rw [hval] at hev
      have hne_v : (gramR_isSymmetric (0 : E →ₗ[ℝ] F)).eigenvectorBasis hE i ≠ 0 :=
        ((gramR_isSymmetric (0 : E →ₗ[ℝ] F)).eigenvectorBasis hE).orthonormal.ne_zero i
      exact (smul_eq_zero.mp hev.symm).resolve_right hne_v
  exact hne (hrev.1 hq).1

end GaussianProtocol

end OpenTheory.Theorems.Generalization.TruncationRisk
