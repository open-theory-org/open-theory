import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Instances.ModArith
import Foundations.Probability.BinomialTail
import Foundations.Probability.ChernoffWitness
import Foundations.Probability.Hypergeometric
import Foundations.Probability.Pinsker
import Foundations.Probability.TotalVariation
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.WithoutReplacement
import Theorems.Limits.SymmetricLabelNoise
import Theorems.Generalization.SymmetricLabelNoise
import Theorems.Instances.ModArith.RelabelledModAdd
import Theorems.Instances.ModArith.RelabelledModAddSampling
import Theorems.Instances.ModArith.FoldedModAdd
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Sharp Task-2 Lower Bounds, Contamination Seal, and Symmetric Label Noise Instantiations

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.Task2TightAndNoise`) closes Task 2's
(`FoldedModAdd`) contamination and sample-complexity lower bounds to their sharp geometric scales,
instantiates the task-agnostic symmetric label-noise theory (`Theorems.Limits.SymmetricLabelNoise`
and `Theorems.Generalization.SymmetricLabelNoise` — zero duplication) to both Task 1 and Task 2,
and exports `Objects.BatchSetup`-grounded `Problems.TheoremFamily` records together with
kernel-checked `Problems.Dominates` / `Problems.StrictlyDominates` edges over `FoldedModAdd`:

1. **Section 1 — Sharp `Θ(q / p²)` Huber Contamination Breakdown & Separation vs. Task 1:**
   tightens Task 2's contamination breakdown threshold from `4 / p` to `4 * q / p²` via the
   shift-`q` transposition `swap (π_in 0) (π_in q) * π_in` (`foldedDisagreeCount ≤ 4 * q`),
   proving complete indistinguishability (`tvDist S₁ S₂ = 0`), minimax exact-recovery error
   `≥ 1 / 2` and expected `0-1` risk `≥ q / p²`, a matching same-observable expected-risk upper
   bound (`< q / p²` for `ε ≤ q / (6 p²)`) paired into the constant-ratio-24 sharp bracket
   `folded_contaminated_sharp_theta_q_div_psq_bracket`, and strict separation from Task 1 whenever
   `144 * q < p`.
2. **Section 2 — Sharp `Ω(p² / q)` & `Ω((p² / q) log (p / q))` Lower Bounds & Separation vs. Task 1:**
   proves `Ω(p² / q)` two-point `leCam_two_point_tv` minimax exact-recovery (`≥ 1 / 4`) and `0-1`
   risk (`≥ q / (2 * p²)`) lower bounds under both `Sampling.IID` and `Sampling.WithoutReplacement`
   for `n ≤ p² / (8 * q)` (directly reusing `Hypergeometric.descFactorial_div_ge_one_sub`), proves
   strict sample-complexity separation from Task 1 (`Θ(p log p)`), and proves a multi-swap
   coupon-collector `Ω((p² / q) log (p / q))` lower bound (version-space ambiguity `≥ 1 / 2` and
   algorithm-independent hypercube minimax error `≥ 1 / 4`, expected risk `≥ q / p²`).
3. **Section 3 — Task 1 & Task 2 Instantiations of `Theorems.{Limits,Generalization}.SymmetricLabelNoise`:**
   directly instantiates `symLabelNoise_zeroOne_risk_eq`, `symLabelNoise_bayesRisk_eq`,
   `symLabelNoise_minEmpErr_pac_bound`, and `symLabelNoise_leCam_kl_lower_bound` to Task 1
   (`Ω(η / (1 - η)²)`) and Task 2 (`Ω(η p² / (q² (1 - η)²))`).
4. **Section 4 — `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` over `FoldedModAdd`:**
   proves kernel-checked dominance of the sharp `4q / p²` contamination breakdown over `FoldedModAdd`'s
   loose `4 / p` breakdown (plus strict dominance witness), kernel-checked dominance of the sharp
   `Ω((p² / q) log (p / q))` multi-swap IID lower bound over `FoldedModAdd.foldedIIDMissingSymbolLower_theoremFamily`
   (`Ω(p log p)`), and `DominatesVia` lifts from general `SymmetricLabelNoise` families to Task 1 & Task 2. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset InformationTheory
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Foundations.Probability
open OpenTheory.Foundations.Probability.Hypergeometric
open OpenTheory.Probability
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.WithoutReplacement
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddSampling
open OpenTheory.Theorems.Instances.ModArith.FoldedModAdd
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Task2TightAndNoise

/-! ## Section 1: Sharp `Θ(q / p²)` Huber Contamination Breakdown & Separation vs. Task 1 -/

section SharpContamination

variable {p q : ℕ} [NeZero p] [NeZero q]

omit [NeZero p] [NeZero q] in
/-- For primes `q < p`, `0` and `(q : ZMod p)` are distinct elements of `ZMod p`. -/
theorem zero_ne_q_zmod (hq : Nat.Prime q) (hqp : q < p) :
    (0 : ZMod p) ≠ (q : ZMod p) := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hqp] at hv
  have hqpos : 0 < q := hq.pos
  omega

omit [NeZero p] [NeZero q] in
/-- For every pair of primes `q < p` with `5 ≤ p`, `8 * q ≤ p * p`. -/
private theorem eight_mul_q_le_sq (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) :
    8 * q ≤ p * p := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hq_le : q ≤ p - 2 := by
    by_contra hgt
    have hq_eq : q = p - 1 := by omega
    have h2dvd : 2 ∣ q := by omega
    rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
    · omega
    · omega
  have hsq : 8 * (p - 2) ≤ p * p := by
    zify [show 2 ≤ p by omega]
    nlinarith
  omega

/-- **Tight shift-`q` transposition disagreement fraction upper bound (`≤ 4 * q / p²`):**
swapping latent input tokens `0` and `(q : ZMod p)` changes at most a `4 * q / p²` fraction of
entries of `relabelFoldedTarget π_in π_out`. -/
theorem foldedDisagreeFrac_inputSwap_zero_q_le
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    foldedDisagreeFrac
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)
        (relabelFoldedTarget π_in π_out) ≤ 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
  unfold foldedDisagreeFrac
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast foldedDisagreeCount_inputSwap_zero_q_le hp hq hqp π_in π_out

/-- Bernoulli's inequality on `[0, 1]`: `(1 - x) ^ n ≥ 1 - n * x` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_mul_le_pow_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - x) * (1 - (k : ℝ) * x) ≤ (1 - x) * (1 - x) ^ k :=
      mul_le_mul_of_nonneg_left ih h1x
    have hquad : 1 - ((k : ℝ) + 1) * x ≤ (1 - x) * (1 - (k : ℝ) * x) := by
      have hnn : 0 ≤ (k : ℝ) * x * x := by positivity
      linarith
    exact hquad.trans hmul

/-- **Constructive sharp Huber contamination indistinguishability at `ε ≥ 4 * q / p²`:**
for primes `q < p` with `5 ≤ p`, any `(π_in, π_out)`, and any contamination rate
`4 * q / p² ≤ ε ≤ 1` (tightening the loose `4 / p` threshold by a full factor `p / q`),
there exist explicit probability noise distributions `Q₁, Q₂` supported entirely on the
`≤ 4 * q`-element disagreement set of `swap (π_in 0) (π_in q) * π_in` making the contaminated
1-sample mixtures 100% identical. -/
theorem folded_contaminated_sharp_breakdown_exists_indistinguishable
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {ε : ℝ≥0∞}
    (hε_lo : ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      Q₁ ((disagreeSet
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)
        (relabelFoldedTarget π_in π_out) : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 ∧
      Q₂ ((disagreeSet
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)
        (relabelFoldedTarget π_in π_out) : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 ∧
      (1 - ε) • foldedIidExampleLaw p q π_in π_out + ε • Q₁ =
        (1 - ε) • foldedIidExampleLaw p q
          (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out + ε • Q₂ := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  let f₁ := relabelFoldedTarget π_in π_out
  let f₂ := relabelFoldedTarget π₂ π_out
  let D : Finset (ZMod p × ZMod p) := disagreeSet f₂ f₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have huv : π_in 0 ≠ π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (π_in.injective h)
  have hne : f₂ ≠ f₁ := inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv
  have hD_nonempty : (D : Set (ZMod p × ZMod p)).Nonempty := by
    by_contra hempty
    apply hne
    funext x
    by_contra hx
    exact hempty ⟨x, by simpa [D, disagreeSet] using hx⟩
  have hD_card_pos : 0 < D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD_nonempty)
  have hD_card_ne0 : (D.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_card_pos)
  have hD_card_top : (D.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D.card
  let φ₁ : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod q := fun x => (x, f₁ x)
  let φ₂ : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod q := fun x => (x, f₂ x)
  have hprob_uD : IsProbabilityMeasure (uniformOn (D : Set (ZMod p × ZMod p))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) hD_nonempty
  let μ₁ : Measure ((ZMod p × ZMod p) × ZMod q) := (uniformOn (D : Set _)).map φ₁
  let μ₂ : Measure ((ZMod p × ZMod p) × ZMod q) := (uniformOn (D : Set _)).map φ₂
  have hprob_μ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob_uD
  have hprob_μ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob_uD
  let δ₀ : ℝ≥0∞ := ENNReal.ofReal (foldedDisagreeFrac f₂ f₁)
  have hδ₀_eq : δ₀ = (D.card : ℝ≥0∞) / ((p * p : ℕ) : ℝ≥0∞) := by
    dsimp only [δ₀, foldedDisagreeFrac, foldedDisagreeCount, disagreeCount]
    have hpp_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp.pos hp.pos)
    rw [← Nat.cast_mul, ENNReal.ofReal_div_of_pos hpp_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hδ₀_le : δ₀ ≤ ε :=
    (ENNReal.ofReal_le_ofReal (foldedDisagreeFrac_inputSwap_zero_q_le hp hq hqp π_in π_out)).trans
      hε_lo
  have hε_ne0 : ε ≠ 0 := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact ne_of_gt (lt_of_lt_of_le hpos hε_lo)
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε_hi
  let ρ_agree : Measure ((ZMod p × ZMod p) × ZMod q) :=
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))).restrict (D : Set _)ᶜ).map φ₁
  have hdecomp : ∀ (π' : Equiv.Perm (ZMod p))
      (hagree : ∀ x, x ∉ (D : Set (ZMod p × ZMod p)) → relabelFoldedTarget π' π_out x = f₁ x),
      foldedIidExampleLaw p q π' π_out =
        ρ_agree + δ₀ • (uniformOn (D : Set (ZMod p × ZMod p))).map
          (fun x => (x, relabelFoldedTarget π' π_out x)) := by
    intro π' hagree
    let φ' : ZMod p × ZMod p → (ZMod p × ZMod p) × ZMod q :=
      fun x => (x, relabelFoldedTarget π' π_out x)
    ext A hA
    rw [foldedIidExampleLaw_eq_map, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.map_apply (measurable_of_countable _) hA,
      Measure.restrict_apply (measurable_of_countable _ hA)]
    have hDmeas : MeasurableSet (D : Set (ZMod p × ZMod p)) := (Set.toFinite _).measurableSet
    have hsplit : uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A) =
        uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)ᶜ) +
          uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)) := by
      have h := measure_inter_add_sdiff (φ' ⁻¹' A) hDmeas
        (μ := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
      rw [Set.sdiff_eq, add_comm] at h; exact h.symm
    have hpart1 : φ' ⁻¹' A ∩ (D : Set _)ᶜ = φ₁ ⁻¹' A ∩ (D : Set _)ᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, φ', φ₁]
      exact ⟨fun ⟨hx, hnotD⟩ => ⟨by rwa [← hagree x hnotD], hnotD⟩,
        fun ⟨hx, hnotD⟩ => ⟨by rwa [hagree x hnotD], hnotD⟩⟩
    have hpart2 : uniformOn (Set.univ : Set (ZMod p × ZMod p)) (φ' ⁻¹' A ∩ (D : Set _)) =
        δ₀ * uniformOn (D : Set (ZMod p × ZMod p)) (φ' ⁻¹' A) := by
      rw [uniformOn_univ, hXcard, hδ₀_eq, uniformOn, cond_apply hDmeas,
        Measure.count_apply_finset, div_eq_mul_inv, div_eq_mul_inv,
        Set.inter_comm (↑D : Set (ZMod p × ZMod p))]
      calc Measure.count (φ' ⁻¹' A ∩ (D : Set _)) * ((p * p : ℕ) : ℝ≥0∞)⁻¹
          = ((D.card : ℝ≥0∞) * (D.card : ℝ≥0∞)⁻¹) *
              (((p * p : ℕ) : ℝ≥0∞)⁻¹ * Measure.count (φ' ⁻¹' A ∩ (D : Set _))) := by
            rw [ENNReal.mul_inv_cancel hD_card_ne0 hD_card_top, one_mul, mul_comm]
        _ = ((D.card : ℝ≥0∞) * ((p * p : ℕ) : ℝ≥0∞)⁻¹) *
              ((D.card : ℝ≥0∞)⁻¹ * Measure.count (φ' ⁻¹' A ∩ (D : Set _))) := by ring
    rw [hsplit, hpart1, hpart2]
  have hρ₁ : foldedIidExampleLaw p q π_in π_out = ρ_agree + δ₀ • μ₁ :=
    hdecomp π_in (fun _ _ => rfl)
  have hρ₂ : foldedIidExampleLaw p q π₂ π_out = ρ_agree + δ₀ • μ₂ :=
    hdecomp π₂ (fun x hx => by
      by_contra hne_x
      exact hx (by simpa [D, disagreeSet] using hne_x))
  let w : ℝ≥0∞ := (1 - ε) * δ₀ / ε
  have hw_le : w ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl hε_ne0) (Or.inl hε_top), one_mul]
    calc (1 - ε) * δ₀ ≤ 1 * δ₀ := mul_le_mul_of_nonneg_right tsub_le_self zero_le
      _ = δ₀ := one_mul δ₀
      _ ≤ ε := hδ₀_le
  have hεw : ε * w = (1 - ε) * δ₀ := ENNReal.mul_div_cancel hε_ne0 hε_top
  let μ₀ : Measure ((ZMod p × ZMod p) × ZMod q) := (2⁻¹ : ℝ≥0∞) • μ₁ + (2⁻¹ : ℝ≥0∞) • μ₂
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let Q₁ : Measure ((ZMod p × ZMod p) × ZMod q) := w • μ₂ + (1 - w) • μ₀
  let Q₂ : Measure ((ZMod p × ZMod p) × ZMod q) := w • μ₁ + (1 - w) • μ₀
  have hprob_Q₁ : IsProbabilityMeasure Q₁ := ⟨by
    simp only [Q₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, tsub_add_cancel_of_le hw_le]⟩
  have hprob_Q₂ : IsProbabilityMeasure Q₂ := ⟨by
    simp only [Q₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_comm, tsub_add_cancel_of_le hw_le]⟩
  have hsupp_μ₁ : μ₁ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : φ₁ ⁻¹' ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = (D : Set _)ᶜ := by
      ext x; simp [φ₁]
    rw [hpre, uniformOn, cond_apply (Set.toFinite _).measurableSet, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hsupp_μ₂ : μ₂ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : φ₂ ⁻¹' ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = (D : Set _)ᶜ := by
      ext x; simp [φ₂]
    rw [hpre, uniformOn, cond_apply (Set.toFinite _).measurableSet, Set.inter_compl_self,
      measure_empty, mul_zero]
  have hsupp_μ₀ : μ₀ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [μ₀, hsupp_μ₁, hsupp_μ₂]
  have hsupp_Q₁ : Q₁ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [Q₁, hsupp_μ₂, hsupp_μ₀]
  have hsupp_Q₂ : Q₂ ((D : Set (ZMod p × ZMod p))ᶜ ×ˢ Set.univ) = 0 := by
    simp [Q₂, hsupp_μ₁, hsupp_μ₀]
  refine ⟨Q₁, Q₂, hprob_Q₁, hprob_Q₂, hsupp_Q₁, hsupp_Q₂, ?_⟩
  ext A _
  rw [hρ₁, hρ₂]
  simp only [Q₁, Q₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc (1 - ε) * (ρ_agree A + δ₀ * μ₁ A) + ε * (w * μ₂ A + (1 - w) * μ₀ A)
      = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₁ A + (ε * w) * μ₂ A +
          (ε * (1 - w)) * μ₀ A := by ring
    _ = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₁ A + ((1 - ε) * δ₀) * μ₂ A +
          (ε * (1 - w)) * μ₀ A := by rw [hεw]
    _ = (1 - ε) * ρ_agree A + ((1 - ε) * δ₀) * μ₂ A + (ε * w) * μ₁ A +
          (ε * (1 - w)) * μ₀ A := by rw [hεw]; ring
    _ = (1 - ε) * (ρ_agree A + δ₀ * μ₂ A) + ε * (w * μ₁ A + (1 - w) * μ₀ A) := by ring

/-- **Sharp `Θ(q / p²)` Huber contamination breakdown minimax lower bound (via `leCam_two_point_tv`):**
for primes `q < p` with `5 ≤ p`, any `(π_in, π_out)`, any sample size `n`, and any contamination
rate `4 * q / p² ≤ ε ≤ 1`, there exist probability noise laws `Q₁, Q₂` and guarded contaminated
dataset laws `S₁, S₂` with `tvDist S₁ S₂ = 0` such that EVERY estimator `A` suffers worst-case
exact-recovery error `≥ 1 / 2` and worst-case expected `0-1` risk `≥ q / p²`. -/
theorem folded_contaminated_sharp_breakdown_leCam_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    {ε : ℝ≥0∞}
    (hε_lo : ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
      (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
      Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw p q
        (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 2) ≤
          max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
              (S₂ {d | A d ≠ relabelFoldedTarget
                (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out})) ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget π_in π_out)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)) ∂S₂)) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hmix_eq⟩ :=
    folded_contaminated_sharp_breakdown_exists_indistinguishable hp hq hqp hp5 π_in π_out
      hε_lo hε_hi
  let S₁ := StatLean.StatisticalLearning.sampleLaw
    ((1 - ε) • foldedIidExampleLaw p q π_in π_out + ε • Q₁) n
  let S₂ := StatLean.StatisticalLearning.sampleLaw
    ((1 - ε) • foldedIidExampleLaw p q π₂ π_out + ε • Q₂) n
  have hG₁ : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out, hQ₁, hε_hi⟩
  have hG₂ : Sampling.GuardedContaminated (foldedIidExampleLaw p q π₂ π_out) Q₂ ε S₂ :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π₂ π_out, hQ₂, hε_hi⟩
  have : IsProbabilityMeasure S₁ := hG₁.isProbabilityMeasure
  have : IsProbabilityMeasure S₂ := hG₂.isProbabilityMeasure
  have hS_eq : S₁ = S₂ := by simp only [S₁, S₂, π₂, hmix_eq]
  have htv0 : Probability.tvDist S₁ S₂ = 0 := by rw [hS_eq, Probability.tvDist_self]
  have huv : π_in 0 ≠ π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (π_in.injective h)
  have hne : relabelFoldedTarget π₂ π_out ≠ relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv
  refine ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv0, ?_, ?_⟩
  · intro A
    let L₁ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π_in π_out then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π₂ π_out then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f; dsimp only [L₁, L₂]
      by_cases h1 : f = relabelFoldedTarget π_in π_out
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv S₁ S₂ (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ =
        S₁ {d | A d ≠ relabelFoldedTarget π_in π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ =
        S₂ {d | A d ≠ relabelFoldedTarget π₂ π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π₂ π_out} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = relabelFoldedTarget π₂ π_out <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rwa [hint1, hint2] at hlc
  · intro A
    have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
    have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
      hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
    have hlc := leCam_two_point_tv S₁ S₂ (h := A)
      (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
      (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    rw [htv0, tsub_zero, mul_one] at hlc
    have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    rwa [hhalf] at hlc

/-- **Matching Expected-Risk Upper Bound below `ε ≤ q / (6 p²)` (exact same observable as
`folded_contaminated_sharp_breakdown_leCam_lower_bound`):**
for primes `q < p`, any `(π_in, π_out)`, any contamination rate `ε ≤ q / (6 p²)`, any guarded
contaminated law `Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S`,
any sample size `n ≥ (18 p² / q) * log (4 p² * ((p! * q!) / 2))`, and any ERM `erm` over
`foldedHypothesisClass p q` satisfying `foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d f*`,
the expected `0-1` risk is `≤ (q - 1 / 2) / p² < q / p²` (both Bochner `ℝ` and Lebesgue `ℝ≥0∞`). -/
theorem folded_contaminated_expected_risk_upper_q_div_psq
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S)
    (hε : ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * ((p : ℝ) * (p : ℝ)))))
    (hsample : (18 * ((p : ℝ) * (p : ℝ)) / (q : ℝ)) *
        Real.log (4 * ((p : ℝ) * (p : ℝ)) *
          (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)) ≤ (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q)
    (herm_min : ∀ d,
      foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)) :
    (∫ d, foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out) ∂S ≤
        ((q : ℝ) - 1 / 2) / ((p : ℝ) * (p : ℝ))) ∧
    (∫ d, foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out) ∂S <
        (q : ℝ) / ((p : ℝ) * (p : ℝ))) ∧
    (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ∂S <
        ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)))) := by
  have : IsProbabilityMeasure S := hG.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hpp_pos : (0 : ℝ) < (p : ℝ) * (p : ℝ) := mul_pos hp_pos hp_pos
  let f_star := relabelFoldedTarget π_in π_out
  let Δ : ℝ := (q : ℝ) / ((p : ℝ) * (p : ℝ))
  let δ : ℝ := 1 / (2 * ((p : ℝ) * (p : ℝ)))
  have hΔ : 0 < Δ := div_pos hq_pos hpp_pos
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    nlinarith
  have hε' : ε ≤ ENNReal.ofReal (Δ / 6) := by
    have hdiv : Δ / 6 = (q : ℝ) / (6 * ((p : ℝ) * (p : ℝ))) := by dsimp only [Δ]; ring
    rwa [hdiv]
  have hsample' : (18 / Δ) *
      Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ) := by
    have h1 : 18 / Δ = 18 * ((p : ℝ) * (p : ℝ)) / (q : ℝ) := by
      dsimp only [Δ]; field_simp [hq_pos.ne', hpp_pos.ne']
    have h2 : 2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ =
        4 * ((p : ℝ) * (p : ℝ)) * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
      dsimp only [δ]; field_simp [hpp_pos.ne']; ring
    rw [h1, h2]
    exact hsample
  let B : Set (Fin n → (ZMod p × ZMod p) × ZMod q) := {d | Δ ≤ foldedDisagreeFrac (erm d) f_star}
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hB_le : S B ≤ ENNReal.ofReal δ := by
    have hsub : B ⊆ {d | ∃ h ∈ foldedHypothesisClass p q,
        Δ ≤ foldedDisagreeFrac h f_star ∧
        foldedEmpErrRate d h ≤ foldedEmpErrRate d f_star} :=
      fun d hd => ⟨erm d, herm_mem d, hd, herm_min d⟩
    exact (measure_mono hsub).trans
      (folded_contaminated_minEmpErr_recovery_bound hp hq hqp π_in π_out hG hΔ hε' hδ0 hδ1 hsample')
  have hpt : ∀ d,
      foldedDisagreeFrac (erm d) f_star ≤
        ((q : ℝ) - 1) / ((p : ℝ) * (p : ℝ)) +
          B.indicator (1 : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ) d := by
    intro d
    by_cases hd : d ∈ B
    · rw [Set.indicator_of_mem hd, Pi.one_apply]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
      have hterm_nn : 0 ≤ ((q : ℝ) - 1) / ((p : ℝ) * (p : ℝ)) :=
        div_nonneg (by linarith) hpp_pos.le
      linarith [foldedDisagreeFrac_le_one (erm d) f_star]
    · rw [Set.indicator_of_notMem hd, add_zero]
      have hlt : foldedDisagreeFrac (erm d) f_star < Δ := not_le.mp hd
      unfold foldedDisagreeFrac at hlt ⊢
      have hnat_lt_R : (foldedDisagreeCount (erm d) f_star : ℝ) < (q : ℝ) :=
        (div_lt_div_iff_of_pos_right hpp_pos).mp hlt
      have hnat_lt : foldedDisagreeCount (erm d) f_star < q := Nat.cast_lt.mp hnat_lt_R
      have hnat_le : (foldedDisagreeCount (erm d) f_star : ℝ) ≤ (q : ℝ) - 1 := by
        have hleR : (foldedDisagreeCount (erm d) f_star : ℝ) + 1 ≤ (q : ℝ) := by
          exact_mod_cast (show foldedDisagreeCount (erm d) f_star + 1 ≤ q from hnat_lt)
        linarith
      exact div_le_div_of_nonneg_right hnat_le hpp_pos.le
  have hint_lhs : Integrable (fun d => foldedDisagreeFrac (erm d) f_star) S :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun d => by
        rw [Real.norm_eq_abs, abs_of_nonneg (foldedDisagreeFrac_nonneg _ _)]
        exact foldedDisagreeFrac_le_one _ _)
  have hint_c : Integrable (fun _ : Fin n → (ZMod p × ZMod p) × ZMod q =>
      ((q : ℝ) - 1) / ((p : ℝ) * (p : ℝ))) S := integrable_const _
  have hint_ind : Integrable (B.indicator (1 : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ)) S :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hint_le : ∫ d, foldedDisagreeFrac (erm d) f_star ∂S ≤
      ((q : ℝ) - 1 / 2) / ((p : ℝ) * (p : ℝ)) := by
    have hmono := integral_mono hint_lhs (hint_c.add hint_ind) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_c hint_ind, integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      integral_indicator_one hB_meas] at hmono
    have hB_real : S.real B ≤ δ := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le
      rwa [ENNReal.toReal_ofReal hδ0.le] at hto
    have hsum_eq :
        ((q : ℝ) - 1) / ((p : ℝ) * (p : ℝ)) + δ = ((q : ℝ) - 1 / 2) / ((p : ℝ) * (p : ℝ)) := by
      dsimp only [δ]; field_simp [hpp_pos.ne']; ring
    linarith
  have hint_lt : ∫ d, foldedDisagreeFrac (erm d) f_star ∂S < (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
    have hgap : ((q : ℝ) - 1 / 2) / ((p : ℝ) * (p : ℝ)) < (q : ℝ) / ((p : ℝ) * (p : ℝ)) :=
      div_lt_div_of_pos_right (by linarith) hpp_pos
    exact lt_of_le_of_lt hint_le hgap
  have hlint_lt :
      ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) f_star) ∂S <
        ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) := by
    have hlint_eq :
        (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) f_star) ∂S) =
          ENNReal.ofReal (∫ d, foldedDisagreeFrac (erm d) f_star ∂S) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Filter.Eventually.of_forall fun _ => foldedDisagreeFrac_nonneg _ _)).symm
    rw [hlint_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hΔ).mpr hint_lt
  exact ⟨hint_le, hint_lt, hlint_lt⟩

/-- **Paired Sharp `Θ(q / p²)` Huber Contamination Breakdown Bracket (constant ratio `24`,
exact same expected-risk observable on both sides):**
below `ε ≤ q / (6 p²)` ERM achieves expected `0-1` risk `< q / p²`, while at `4 q / p² ≤ ε ≤ 1`
no estimator at any sample size can avoid expected `0-1` risk `≥ q / p²`. -/
theorem folded_contaminated_sharp_theta_q_div_psq_bracket
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) :
    (∃ n : ℕ, 1 ≤ n ∧
      ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
        {ε : ℝ≥0∞}, ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * ((p : ℝ) * (p : ℝ)))) →
      ∀ (Q : Measure ((ZMod p × ZMod p) × ZMod q))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S →
      ∀ (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)),
        (∀ d, erm d ∈ foldedHypothesisClass p q) →
        (∀ d, foldedEmpErrRate d (erm d) ≤
          foldedEmpErrRate d (relabelFoldedTarget π_in π_out)) →
        (∫ d, foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out) ∂S <
          (q : ℝ) / ((p : ℝ) * (p : ℝ))) ∧
        (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ∂S <
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))))) ∧
    (∀ {ε : ℝ≥0∞}, ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε → ε ≤ 1 →
      ∀ (n : ℕ) (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)),
      ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
        (Q : Measure ((ZMod p × ZMod p) × ZMod q))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S ∧
        ((q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
          ∫ d, foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out) ∂S) ∧
        (ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
          ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S)) := by
  constructor
  · let B : ℝ := (18 * ((p : ℝ) * (p : ℝ)) / (q : ℝ)) *
      Real.log (4 * ((p : ℝ) * (p : ℝ)) * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ))
    let n₀ : ℕ := max 1 (Nat.ceil B)
    refine ⟨n₀, le_max_left 1 _, ?_⟩
    intro π_in π_out ε hε Q S hG erm herm_mem herm_min
    have hsample : B ≤ (n₀ : ℝ) :=
      (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 (Nat.ceil B))
    have hup := folded_contaminated_expected_risk_upper_q_div_psq hp hq hqp π_in π_out
      hG hε hsample erm herm_mem herm_min
    exact ⟨hup.2.1, hup.2.2⟩
  · intro ε hε_lo hε_hi n A
    let π₁ : Equiv.Perm (ZMod p) := Equiv.refl (ZMod p)
    let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π₁ 0) (π₁ (q : ZMod p)) * π₁
    let π_out : Equiv.Perm (ZMod q) := Equiv.refl (ZMod q)
    obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, _, _, hrisk⟩ :=
      folded_contaminated_sharp_breakdown_leCam_lower_bound hp hq hqp hp5 π₁ π_out n hε_lo hε_hi
    have : IsProbabilityMeasure S₁ := hG₁.isProbabilityMeasure
    have : IsProbabilityMeasure S₂ := hG₂.isProbabilityMeasure
    have hlint_eq :
        ∀ (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)) [IsProbabilityMeasure S]
          (f : ZMod p × ZMod p → ZMod q),
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) f) ∂S) =
            ENNReal.ofReal (∫ d, foldedDisagreeFrac (A d) f ∂S) := by
      intro S _ f
      have hint : Integrable (fun d => foldedDisagreeFrac (A d) f) S :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun d => by
            rw [Real.norm_eq_abs, abs_of_nonneg (foldedDisagreeFrac_nonneg _ _)]
            exact foldedDisagreeFrac_le_one _ _)
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => foldedDisagreeFrac_nonneg _ _)).symm
    rcases le_max_iff.mp (hrisk A) with h1 | h2
    · refine ⟨π₁, π_out, Q₁, S₁, hG₁, ?_, h1⟩
      have h1' := h1
      rw [hlint_eq S₁] at h1'
      have hnn : 0 ≤ ∫ d, foldedDisagreeFrac (A d) (relabelFoldedTarget π₁ π_out) ∂S₁ :=
        integral_nonneg fun d => foldedDisagreeFrac_nonneg _ _
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h1'
    · refine ⟨π₂, π_out, Q₂, S₂, hG₂, ?_, h2⟩
      have h2' := h2
      rw [hlint_eq S₂] at h2'
      have hnn : 0 ≤ ∫ d, foldedDisagreeFrac (A d) (relabelFoldedTarget π₂ π_out) ∂S₂ :=
        integral_nonneg fun d => foldedDisagreeFrac_nonneg _ _
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h2'

/-- **Strict Huber contamination breakdown separation (Task 2 breaks down strictly earlier than
Task 1):** whenever `144 * q < p`, there exists `ε ∈ (0, 1 / (36 * p))` where Task 1 recovers
w.p. `≥ 1 - δ` while Task 2 is minimax impossible (`tvDist = 0`, error `≥ 1 / 2`, risk `≥ q / p²`). -/
theorem folded_contaminated_separation_vs_task1
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hsep_pq : 144 * q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : ℕ} (hsample : 48 * (p : ℝ) * Real.log (6 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    ∃ ε ∈ Set.Ioo (0 : ℝ≥0∞) (ENNReal.ofReal (1 / (36 * (p : ℝ)))),
      (∀ (Q : Measure ((ZMod p × ZMod p) × ZMod p))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
        Sampling.GuardedContaminated (iidExampleLaw p π_in) Q ε S →
        S {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π_in ∧
          empErrRate d f ≤ empErrRate d (relabelTarget π_in)} ≤ ENNReal.ofReal δ) ∧
      (∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
        (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
        Sampling.GuardedContaminated (foldedIidExampleLaw p q
          (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) Q₂ ε S₂ ∧
        Probability.tvDist S₁ S₂ = 0 ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal (1 / 2) ≤
            max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
                (S₂ {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out})) ∧
        (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
            max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget π_in π_out)) ∂S₁)
                (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget
                    (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)) ∂S₂))) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hqp : q < p := by omega
  have hp5 : 5 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  let ε : ℝ≥0∞ := ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)))
  have hrate_lt : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) < 1 / (36 * (p : ℝ)) := by
    rw [div_lt_div_iff₀ (mul_pos hp_pos hp_pos) (by positivity)]
    have h144 : 144 * (q : ℝ) < (p : ℝ) := by exact_mod_cast hsep_pq
    nlinarith
  have hrate_le1 : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 1 := by
    have h36 : 1 / (36 * (p : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    exact hrate_lt.le.trans h36
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hε_lt : ε < ENNReal.ofReal (1 / (36 * (p : ℝ))) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrate_lt
  have hε_le1 : ε ≤ 1 := ENNReal.ofReal_le_one.mpr hrate_le1
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, ?_, ?_⟩
  · intro Q S hG
    exact contaminated_minEmpErr_recovery_bound (by omega) π_in hG hε_lt.le hδ0 hδ1 hsample
  · exact folded_contaminated_sharp_breakdown_leCam_lower_bound hp hq hqp hp5 π_in π_out n
      le_rfl hε_le1

/-- Corollary: `ℝ≥0∞` expected `0-1` risk `< q / p²` for every min-empirical-error ERM over
`foldedHypothesisClass p q` under `ε ≤ q / (6 * p²)`. -/
theorem folded_contaminated_expected_risk_lt_q_div_psq
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S)
    (hε : ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * (p : ℝ) * (p : ℝ))))
    (hsample : (18 * ((p : ℝ) * (p : ℝ)) / (q : ℝ)) *
        Real.log (4 * ((p : ℝ) * (p : ℝ)) * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)) ≤
        (n : ℝ))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q)
    (herm_min : ∀ d, ∀ h ∈ foldedHypothesisClass p q,
      foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d h) :
    ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ∂S <
      ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) := by
  have hε' : ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * ((p : ℝ) * (p : ℝ)))) := by
    rwa [show 6 * ((p : ℝ) * (p : ℝ)) = 6 * (p : ℝ) * (p : ℝ) by ring]
  exact (folded_contaminated_expected_risk_upper_q_div_psq hp hq hqp π_in π_out hG hε' hsample
    erm herm_mem (fun d => herm_min d _ ⟨(π_in, π_out), rfl⟩)).2.2

end SharpContamination

/-! ## Section 2: Sharp `Ω(p² / q)` & `Ω((p² / q) log (p / q))` Lower Bounds & Separation vs. Task 1 -/

section SharpSampleLowerBounds

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- **Sharp two-point IID TV upper bound for latent `(0, q)` swap:**
`tvDist ≤ 1 - (1 - 4 * q / p²) ^ n`. -/
theorem tvDist_folded_iid_swap0q_le
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
        (foldedIidDatasetLaw p q
          (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n) ≤
      1 - ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  rw [foldedIidDatasetLaw_eq_map π_in π_out n, foldedIidDatasetLaw_eq_map π₂ π_out n]
  have htv := tvDist_deterministic_map_le
    (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (f₁ := relabelFoldedTarget π_in π_out) (f₂ := relabelFoldedTarget π₂ π_out)
    (measurable_of_countable _) (measurable_of_countable _) (Set.toFinite _).measurableSet
  refine htv.trans (tsub_le_tsub_left ?_ 1)
  have hG_eq :
      (Measure.pi fun _ : Fin n => uniformOn (Set.univ : Set (ZMod p × ZMod p)))
          {x | ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        ENNReal.ofReal
          ((1 - foldedDisagreeFrac (relabelFoldedTarget π₂ π_out)
            (relabelFoldedTarget π_in π_out)) ^ n) := by
    have hpi : {x : Fin n → ZMod p × ZMod p |
          ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        Set.univ.pi (fun _ : Fin n =>
          {x : ZMod p × ZMod p |
            relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x}) := by
      ext x; simp [eq_comm]
    rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : uniformOn (Set.univ : Set (ZMod p × ZMod p))
          {x | relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x} =
        ENNReal.ofReal (1 - foldedDisagreeFrac (relabelFoldedTarget π₂ π_out)
          (relabelFoldedTarget π_in π_out)) := by
      have hc : {x : ZMod p × ZMod p |
            relabelFoldedTarget π₂ π_out x = relabelFoldedTarget π_in π_out x} =
          {x : ZMod p × ZMod p |
            relabelFoldedTarget π₂ π_out x ≠ relabelFoldedTarget π_in π_out x}ᶜ := by ext x; simp
      rw [hc, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ,
        show uniformOn (Set.univ : Set (ZMod p × ZMod p))
            {x | relabelFoldedTarget π₂ π_out x ≠ relabelFoldedTarget π_in π_out x} =
          ENNReal.ofReal (disagreeFrac (relabelFoldedTarget π₂ π_out)
            (relabelFoldedTarget π_in π_out)) from taskDist_uniformOn_eq_disagreeFrac _ _,
        ← foldedDisagreeFrac_eq_disagreeFrac,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (foldedDisagreeFrac_nonneg _ _)]
    rw [h1, ENNReal.ofReal_pow (sub_nonneg.mpr (foldedDisagreeFrac_le_one _ _))]
  rw [hG_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h4q_le : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos hp_pos hp_pos)]
    have h8 : 8 * q ≤ p * p := eight_mul_q_le_sq hp hq hqp hp5
    have h8R : 8 * (q : ℝ) ≤ (p : ℝ) * (p : ℝ) := by exact_mod_cast h8
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hdis := foldedDisagreeFrac_inputSwap_zero_q_le hp hq hqp π_in π_out
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) n)

/-- **Sharp `Ω(p² / q)` IID exact-recovery and `0-1` risk lower bound (`leCam_two_point_tv`):**
for primes `q < p` with `5 ≤ p` and ANY sample size `n ≤ p² / (8 * q)`, EVERY estimator `A`
suffers minimax exact-recovery error `≥ 1 / 4` and minimax expected `0-1` risk `≥ q / (2 * p²)`. -/
theorem folded_iid_twoPoint_sharp_swap0q_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {n : ℕ} (hn_small : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) ≤
      max (foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out})
          (foldedIidDatasetLaw p q
              (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n
            {d | A d ≠ relabelFoldedTarget
              (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}) ∧
    ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
        (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) ∧
    ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
        (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
            ∂foldedIidDatasetLaw p q π_in π_out n)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
            ∂foldedIidDatasetLaw p q
              (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have h8 : 8 * q ≤ p * p := eight_mul_q_le_sq hp hq hqp hp5
  have h4q_le1 : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos hp_pos hp_pos)]
    have h8R : 8 * (q : ℝ) ≤ (p : ℝ) * (p : ℝ) := by exact_mod_cast h8
    linarith
  have hpow_ge_half : (1 / 2 : ℝ) ≤ (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n := by
    have hbern := one_sub_mul_le_pow_one_sub
      (x := 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) (by positivity) h4q_le1 n
    have hnx : (n : ℝ) * (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ 1 / 2 := by
      have h1 : (n : ℝ) * (8 * (q : ℝ)) ≤ (p : ℝ) * (p : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hn_small
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hp_pos hp_pos) (by norm_num)]
      linarith
    linarith
  have huv : π_in 0 ≠ π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (π_in.injective h)
  have hne : relabelFoldedTarget π₂ π_out ≠ relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv
  have h1tv : ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) ≤
      1 - Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
        (foldedIidDatasetLaw p q π₂ π_out n) := by
    have h := tvDist_folded_iid_swap0q_le hp hq hqp hp5 π_in π_out n
    have hle1 : ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by linarith) (by
        have : (0 : ℝ) ≤ 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by positivity
        linarith))
    have hsub := tsub_le_tsub_left h (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) -
        (1 - ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n)) =
        ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1
    rwa [hid] at hsub
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (by linarith)
  · let L₁ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π_in π_out then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π₂ π_out then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f; dsimp only [L₁, L₂]
      by_cases h1 : f = relabelFoldedTarget π_in π_out
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv
      (foldedIidDatasetLaw p q π_in π_out n) (foldedIidDatasetLaw p q π₂ π_out n)
      (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂foldedIidDatasetLaw p q π_in π_out n =
        foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂foldedIidDatasetLaw p q π₂ π_out n =
        foldedIidDatasetLaw p q π₂ π_out n {d | A d ≠ relabelFoldedTarget π₂ π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π₂ π_out} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = relabelFoldedTarget π₂ π_out <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rw [hint1, hint2] at hlc
    calc ENNReal.ofReal ((1 / 2 : ℝ) * (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n)
        = ENNReal.ofReal (1 / 2) *
            ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 2) *
            (1 - Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
              (foldedIidDatasetLaw p q π₂ π_out n)) := by gcongr
      _ ≤ max (foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out})
              (foldedIidDatasetLaw p q π₂ π_out n {d | A d ≠ relabelFoldedTarget π₂ π_out}) := hlc
  · refine ENNReal.ofReal_le_ofReal ?_
    calc (q : ℝ) / (2 * (p : ℝ) * (p : ℝ))
        = (q : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 / 2) := by ring
      _ ≤ (q : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n :=
          mul_le_mul_of_nonneg_left hpow_ge_half (by positivity)
  · have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
    have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
      hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
    have hlc := leCam_two_point_tv
      (foldedIidDatasetLaw p q π_in π_out n) (foldedIidDatasetLaw p q π₂ π_out n) (h := A)
      (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
      (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    calc ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
            (1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n)
        = ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
            ENNReal.ofReal ((1 - 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ^ n) := by
          rw [hhalf, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
            (1 - Probability.tvDist (foldedIidDatasetLaw p q π_in π_out n)
              (foldedIidDatasetLaw p q π₂ π_out n)) := by gcongr
      _ ≤ max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
                ∂foldedIidDatasetLaw p q π_in π_out n)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π₂ π_out))
                ∂foldedIidDatasetLaw p q π₂ π_out n) := hlc

/-- **Sharp two-point WithoutReplacement TV upper bound for latent `(0, q)` swap:**
`tvDist S₁ S₂ ≤ 1 - ((p² - 4 * q).descFactorial n) / ((p²).descFactorial n)`. -/
theorem tvDist_folded_wor_swap0q_le
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {n : ℕ} (hn : n ≤ p * p)
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS₁ : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁)
    (hS₂ : Sampling.WithoutReplacement
      (relabelFoldedTask (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) S₂) :
    Probability.tvDist S₁ S₂ ≤
      1 - ENNReal.ofReal
        (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn
  have : IsProbabilityMeasure (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn_injective hnX
  rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out) hS₁,
    withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π₂ π_out) hS₂]
  have htv := tvDist_deterministic_map_le
    (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x})
    (f₁ := relabelFoldedTarget π_in π_out) (f₂ := relabelFoldedTarget π₂ π_out)
    (measurable_of_countable _) (measurable_of_countable _) (Set.toFinite _).measurableSet
  refine htv.trans (tsub_le_tsub_left ?_ 1)
  have hG_eq :
      uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}
          {x | ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        ENNReal.ofReal
          (((p * p - foldedDisagreeCount (relabelFoldedTarget π₂ π_out)
            (relabelFoldedTarget π_in π_out)).descFactorial n : ℝ) /
            ((p * p).descFactorial n : ℝ)) := by
    have hset : {x : Fin n → ZMod p × ZMod p |
          ∀ i, relabelFoldedTarget π_in π_out (x i) = relabelFoldedTarget π₂ π_out (x i)} =
        {x | ∀ i, x i ∉ disagreeSet (relabelFoldedTarget π₂ π_out)
          (relabelFoldedTarget π_in π_out)} := by
      ext x; simp [disagreeSet, eq_comm]
    rw [hset, uniformOn_injective_avoid_eq hnX, hXcard]; rfl
  rw [hG_eq]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hdis_le := foldedDisagreeCount_inputSwap_zero_q_le hp hq hqp π_in π_out
  exact_mod_cast Nat.descFactorial_le n (Nat.sub_le_sub_left hdis_le (p * p))

/-- **Sharp `Ω(p² / q)` WithoutReplacement exact-recovery and `0-1` risk lower bound
(directly reusing `Hypergeometric.descFactorial_div_ge_one_sub`):** for primes `q < p` with
`5 ≤ p` and ANY `n ≤ p² / (8 * q)`, EVERY estimator `A` suffers minimax exact-recovery error
`≥ 1 / 4` and minimax expected `0-1` risk `≥ q / (2 * p²)`. -/
theorem folded_wor_twoPoint_sharp_swap0q_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {n : ℕ} (hn_small : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)))
    {S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS₁ : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁)
    (hS₂ : Sampling.WithoutReplacement
      (relabelFoldedTask (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) S₂)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) *
        (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) *
        (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) ≤
      max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
          (S₂ {d | A d ≠ relabelFoldedTarget
            (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}) ∧
    ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
        (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) ∧
    ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
        (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
            (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out)) ∂S₂) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have h8 : 8 * q ≤ p * p := eight_mul_q_le_sq hp hq hqp hp5
  have h4q_le : 4 * q ≤ p * p := by omega
  have hn_le : n ≤ p * p := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    have h1 : (n : ℝ) * (8 * (q : ℝ)) ≤ (p : ℝ) * (p : ℝ) :=
      (le_div_iff₀ (by positivity)).mp hn_small
    have h2 : (n : ℝ) ≤ (p : ℝ) * (p : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast h2
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn_le
  have : IsProbabilityMeasure S₁ := isProbabilityMeasure_withoutReplacement_of_le hnX hS₁
  have : IsProbabilityMeasure S₂ := isProbabilityMeasure_withoutReplacement_of_le hnX hS₂
  have hratio_ge_half :
      (1 / 2 : ℝ) ≤ ((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ) := by
    have hlin := Hypergeometric.descFactorial_div_ge_one_sub (N := p * p) (k := 4 * q) (n := n)
      (Nat.mul_pos hp.pos hp.pos) h4q_le hn_le
    have hnx : (n : ℝ) * ((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) ≤ 1 / 2 := by
      have h1 : (n : ℝ) * (8 * (q : ℝ)) ≤ (p : ℝ) * (p : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hn_small
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        div_le_div_iff₀ (mul_pos hp_pos hp_pos) (by norm_num)]
      linarith
    linarith
  have hratio_le1 : ((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ) ≤ 1 := by
    have hden_pos : (0 : ℝ) < ((p * p).descFactorial n : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn_le)
    rw [div_le_one hden_pos]
    exact_mod_cast Nat.descFactorial_le n (Nat.sub_le _ _)
  have h1tv :
      ENNReal.ofReal (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ≤
        1 - Probability.tvDist S₁ S₂ := by
    have h := tvDist_folded_wor_swap0q_le hp hq hqp π_in π_out hn_le hS₁ hS₂
    have hle1 :
        ENNReal.ofReal (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hratio_le1
    have hsub := tsub_le_tsub_left h (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) -
        (1 - ENNReal.ofReal (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ))) =
        ENNReal.ofReal (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) :=
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1
    rwa [hid] at hsub
  have huv : π_in 0 ≠ π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (π_in.injective h)
  have hne : relabelFoldedTarget π₂ π_out ≠ relabelFoldedTarget π_in π_out :=
    inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (by linarith)
  · let L₁ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π_in π_out then 0 else 1
    let L₂ : (ZMod p × ZMod p → ZMod q) → ℝ :=
      fun f => if f = relabelFoldedTarget π₂ π_out then 0 else 1
    have hsep : ∀ f, (1 : ℝ) ≤ L₁ f + L₂ f := by
      intro f; dsimp only [L₁, L₂]
      by_cases h1 : f = relabelFoldedTarget π_in π_out
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_tv S₁ S₂ (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ =
        S₁ {d | A d ≠ relabelFoldedTarget π_in π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ =
        S₂ {d | A d ≠ relabelFoldedTarget π₂ π_out} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) =
          ({d | A d ≠ relabelFoldedTarget π₂ π_out} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = relabelFoldedTarget π₂ π_out <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rw [hint1, hint2] at hlc
    calc ENNReal.ofReal ((1 / 2 : ℝ) *
            (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)))
        = ENNReal.ofReal (1 / 2) *
            ENNReal.ofReal (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) :=
          ENNReal.ofReal_mul (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 2) * (1 - Probability.tvDist S₁ S₂) := by gcongr
      _ ≤ max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
              (S₂ {d | A d ≠ relabelFoldedTarget π₂ π_out}) := hlc
  · refine ENNReal.ofReal_le_ofReal ?_
    calc (q : ℝ) / (2 * (p : ℝ) * (p : ℝ))
        = (q : ℝ) / ((p : ℝ) * (p : ℝ)) * (1 / 2) := by ring
      _ ≤ (q : ℝ) / ((p : ℝ) * (p : ℝ)) *
            (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_ge_half (by positivity)
  · have hsep_val : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
      rw [foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
    have hsep : ∀ f, 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget π_in π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out) := fun f =>
      hsep_val.trans (foldedDisagreeFrac_triangle _ _ f)
    have hlc := leCam_two_point_tv S₁ S₂ (h := A)
      (L₁ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
      (L₂ := fun f => foldedDisagreeFrac f (relabelFoldedTarget π₂ π_out))
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hhalf : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2 = (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by ring
    calc ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)) *
            (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)))
        = ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
            ENNReal.ofReal (((p * p - 4 * q).descFactorial n : ℝ) / ((p * p).descFactorial n : ℝ)) := by
          rw [hhalf, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) *
            (1 - Probability.tvDist S₁ S₂) := by gcongr
      _ ≤ max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π₂ π_out)) ∂S₂) := hlc

/-- **Strict exact-recovery sample-complexity separation (Task 2 `Ω(p² / q)` strictly harder than
Task 1 `Θ(p log p)`):** whenever `64 * q * log (4 * p / δ) + 1 ≤ p`, there exists `n` where Task 1
recovers w.p. `≥ 1 - δ` while Task 2 suffers minimax exact-recovery error `≥ 1 / 4` and expected
`0-1` risk `≥ q / (2 * p²)`. -/
theorem task2_strictly_harder_than_task1_exact_recovery
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hgap : 64 * (q : ℝ) * Real.log (4 * (p : ℝ) / δ) + 1 ≤ (p : ℝ)) :
    ∃ n : ℕ,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)) ∧
      iidDatasetLaw p π_in n
        {d | ∃ f ∈ relabelHypothesisClass p, f ≠ relabelTarget π_in ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal (1 / 4) ≤
          max (foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out})
              (foldedIidDatasetLaw p q
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n
                {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out})) ∧
      (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
                ∂foldedIidDatasetLaw p q π_in π_out n)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                  (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
                ∂foldedIidDatasetLaw p q
                  (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out n)) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (p : ℝ) / δ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have h12 : (12 : ℝ) ≤ 4 * (p : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 4 * (p : ℝ) / δ)
    rwa [Real.log_exp] at h
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hp_big : (129 : ℝ) ≤ (p : ℝ) := by nlinarith
  have hp5 : 5 ≤ p := by
    have h5R : (5 : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast h5R
  have h8q_le_p : 8 * (q : ℝ) ≤ (p : ℝ) := by nlinarith
  let L : ℝ := 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  let n : ℕ := Nat.ceil L
  have hn_ge : L ≤ (n : ℝ) := Nat.le_ceil L
  have hn_lt : (n : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_nn
  have hn_le_U : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (L + 1) * (8 * (q : ℝ)) ≤ (p : ℝ) * (p : ℝ) := by
      dsimp only [L]
      nlinarith
    nlinarith
  refine ⟨n, hn_ge, hn_le_U, ?_, ?_, ?_⟩
  · exact iid_distance_stratified_recovery_bound (by omega) π_in hδ0 hδ1 hn_ge
  · intro A
    have h := folded_iid_twoPoint_sharp_swap0q_lower_bound hp hq hqp hp5 π_in π_out hn_le_U A
    exact h.1.trans h.2.1
  · intro A
    have h := folded_iid_twoPoint_sharp_swap0q_lower_bound hp hq hqp hp5 π_in π_out hn_le_U A
    exact h.2.2.1.trans h.2.2.2

/-! ### Multi-Swap Coupon-Collector `Ω((p² / q) log (p / q))` Lower Bounds (Version-Space & Minimax) -/

/-- The `k`-th left shift token `a_k = 2 * k * q` in `ZMod p`. -/
private def shiftLeftTok (p q : ℕ) [NeZero p] (k : ℕ) : ZMod p :=
  ((2 * k * q : ℕ) : ZMod p)

/-- The `k`-th right shift token `b_k = (2 * k + 1) * q` in `ZMod p`. -/
private def shiftRightTok (p q : ℕ) [NeZero p] (k : ℕ) : ZMod p :=
  (((2 * k + 1) * q : ℕ) : ZMod p)

private theorem foldMod_add_eq_zero_of_dvd_lt {u v : ZMod p}
    (hu : q ∣ u.val) (hv : q ∣ v.val) (hsum : u.val + v.val < p) :
    foldMod p q (u + v) = 0 := by
  unfold foldMod
  rw [ZMod.val_add, Nat.mod_eq_of_lt hsum, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_add hu hv

private theorem exp_neg_two_mul_le_one_sub' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_iff₀ (Real.exp_pos (2 * x))]
  linarith

private def hypercubeSwapFun (p q M : ℕ) [NeZero p] (σ : Fin M → Bool) (x : ZMod p) : ZMod p :=
  if x.val < 2 * M * q ∧ q ∣ x.val then
    let k : ℕ := x.val / (2 * q)
    if hk : k < M then
      if σ ⟨k, hk⟩ then
        if (x.val / q) % 2 = 0 then x + (q : ZMod p) else x - (q : ZMod p)
      else x
    else x
  else x

omit [NeZero q] in
private theorem hypercubeSwapFun_apply_left (hq : 0 < q) {M : ℕ} (hMp : 2 * M * q ≤ p)
    (σ : Fin M → Bool) (k : Fin M) :
    hypercubeSwapFun p q M σ (shiftLeftTok p q k.val) =
      if σ k then shiftRightTok p q k.val else shiftLeftTok p q k.val := by
  have hlt1 : 2 * k.val * q < 2 * M * q := by nlinarith [k.isLt]
  have hltp : 2 * k.val * q < p := lt_of_lt_of_le hlt1 hMp
  have hval : (shiftLeftTok p q k.val).val = 2 * k.val * q := by
    unfold shiftLeftTok
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltp]
  have hdvd : q ∣ (shiftLeftTok p q k.val).val := by rw [hval]; exact ⟨2 * k.val, by ring⟩
  have hdiv2q : (shiftLeftTok p q k.val).val / (2 * q) = k.val := by
    rw [hval, show 2 * k.val * q = (2 * q) * k.val by ring, Nat.mul_div_right _ (by omega)]
  have hdivq : (shiftLeftTok p q k.val).val / q = 2 * k.val := by
    rw [hval, Nat.mul_div_left _ hq]
  have hsum : shiftLeftTok p q k.val + (q : ZMod p) = shiftRightTok p q k.val := by
    unfold shiftLeftTok shiftRightTok
    push_cast; ring
  unfold hypercubeSwapFun
  have hcond : (shiftLeftTok p q k.val).val < 2 * M * q ∧ q ∣ (shiftLeftTok p q k.val).val :=
    ⟨by omega, hdvd⟩
  have hk_lt : (shiftLeftTok p q k.val).val / (2 * q) < M := by rw [hdiv2q]; exact k.isLt
  simp only [hcond, and_self, ↓reduceIte, hk_lt, ↓reduceDIte]
  have hfin : (⟨(shiftLeftTok p q k.val).val / (2 * q), hk_lt⟩ : Fin M) = k := Fin.ext hdiv2q
  rw [hfin, hdivq, Nat.mul_mod_right]
  simp only [↓reduceIte, hsum]

omit [NeZero q] in
private theorem hypercubeSwapFun_apply_right (hq : 0 < q) {M : ℕ} (hMp : 2 * M * q ≤ p)
    (σ : Fin M → Bool) (k : Fin M) :
    hypercubeSwapFun p q M σ (shiftRightTok p q k.val) =
      if σ k then shiftLeftTok p q k.val else shiftRightTok p q k.val := by
  have hlt1 : (2 * k.val + 1) * q < 2 * M * q := by nlinarith [k.isLt]
  have hltp : (2 * k.val + 1) * q < p := lt_of_lt_of_le hlt1 hMp
  have hval : (shiftRightTok p q k.val).val = (2 * k.val + 1) * q := by
    unfold shiftRightTok
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltp]
  have hdvd : q ∣ (shiftRightTok p q k.val).val := by rw [hval]; exact ⟨2 * k.val + 1, by ring⟩
  have hdiv2q : (shiftRightTok p q k.val).val / (2 * q) = k.val := by
    rw [hval]
    have heq : (2 * k.val + 1) * q = (2 * q) * k.val + q := by ring
    rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hdivq : (shiftRightTok p q k.val).val / q = 2 * k.val + 1 := by
    rw [hval, Nat.mul_div_left _ hq]
  have hsub : shiftRightTok p q k.val - (q : ZMod p) = shiftLeftTok p q k.val := by
    unfold shiftLeftTok shiftRightTok
    push_cast; ring
  unfold hypercubeSwapFun
  have hcond : (shiftRightTok p q k.val).val < 2 * M * q ∧ q ∣ (shiftRightTok p q k.val).val :=
    ⟨by omega, hdvd⟩
  have hk_lt : (shiftRightTok p q k.val).val / (2 * q) < M := by rw [hdiv2q]; exact k.isLt
  simp only [hcond, and_self, ↓reduceIte, hk_lt, ↓reduceDIte]
  have hfin : (⟨(shiftRightTok p q k.val).val / (2 * q), hk_lt⟩ : Fin M) = k := Fin.ext hdiv2q
  rw [hfin, hdivq]
  have hodd : (2 * k.val + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte, hsub]

omit [NeZero q] in
private theorem hypercubeSwapFun_apply_other {M : ℕ} (hMp : 2 * M * q ≤ p)
    (σ : Fin M → Bool) {x : ZMod p}
    (hx : ∀ k : Fin M, x ≠ shiftLeftTok p q k.val ∧ x ≠ shiftRightTok p q k.val) :
    hypercubeSwapFun p q M σ x = x := by
  unfold hypercubeSwapFun
  by_cases h1 : x.val < 2 * M * q ∧ q ∣ x.val
  · exfalso
    obtain ⟨h1a, ⟨m, hm⟩⟩ := h1
    have hmq : m < 2 * M := by nlinarith
    let k : Fin M := ⟨m / 2, by omega⟩
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · apply (hx k).1
      apply ZMod.val_injective p
      have hk_val : k.val = r := by dsimp only [k]; omega
      have hltp : 2 * k.val * q < p := lt_of_lt_of_le (by nlinarith [k.isLt]) hMp
      unfold shiftLeftTok
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltp, hm, hr, hk_val]; ring
    · apply (hx k).2
      apply ZMod.val_injective p
      have hk_val : k.val = r := by dsimp only [k]; omega
      have hltp : (2 * k.val + 1) * q < p := lt_of_lt_of_le (by nlinarith [k.isLt]) hMp
      unfold shiftRightTok
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltp, hm, hr, hk_val]; ring
  · simp [h1]

omit [NeZero q] in
private theorem hypercubeSwapFun_involutive (hq : 0 < q) {M : ℕ} (hMp : 2 * M * q ≤ p)
    (σ : Fin M → Bool) (x : ZMod p) :
    hypercubeSwapFun p q M σ (hypercubeSwapFun p q M σ x) = x := by
  by_cases h : ∃ k : Fin M, x = shiftLeftTok p q k.val ∨ x = shiftRightTok p q k.val
  · obtain ⟨k, rfl | rfl⟩ := h
    · rw [hypercubeSwapFun_apply_left hq hMp σ k]
      cases hσ : σ k
      · simp [hypercubeSwapFun_apply_left hq hMp σ k, hσ]
      · simp [hypercubeSwapFun_apply_right hq hMp σ k, hσ]
    · rw [hypercubeSwapFun_apply_right hq hMp σ k]
      cases hσ : σ k
      · simp [hypercubeSwapFun_apply_right hq hMp σ k, hσ]
      · simp [hypercubeSwapFun_apply_left hq hMp σ k, hσ]
  · push Not at h
    rw [hypercubeSwapFun_apply_other hMp σ h, hypercubeSwapFun_apply_other hMp σ h]

private def hypercubePerm (p q M : ℕ) [NeZero p] (hq : 0 < q) (hMp : 2 * M * q ≤ p)
    (σ : Fin M → Bool) : Equiv.Perm (ZMod p) where
  toFun := hypercubeSwapFun p q M σ
  invFun := hypercubeSwapFun p q M σ
  left_inv := hypercubeSwapFun_involutive hq hMp σ
  right_inv := hypercubeSwapFun_involutive hq hMp σ

omit [NeZero q] in
private theorem hypercubePerm_update_eq (hq : 0 < q) {M : ℕ} (hMp : 2 * M * q ≤ p)
    (σ : Fin M → Bool) (i : Fin M) :
    hypercubePerm p q M hq hMp (Function.update σ i (!σ i)) =
      Equiv.swap (shiftLeftTok p q i.val) (shiftRightTok p q i.val) *
        hypercubePerm p q M hq hMp σ := by
  ext x
  simp only [hypercubePerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
  by_cases h : ∃ k : Fin M, x = shiftLeftTok p q k.val ∨ x = shiftRightTok p q k.val
  · obtain ⟨k, rfl | rfl⟩ := h
    · rw [hypercubeSwapFun_apply_left hq hMp (Function.update σ i (!σ i)) k,
        hypercubeSwapFun_apply_left hq hMp σ k]
      by_cases hki : k = i
      · subst hki
        cases hσ : σ k <;> simp [Function.update_self]
      · have hne1 : shiftLeftTok p q k.val ≠ shiftLeftTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftLeftTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          exact hki (Fin.ext (by nlinarith))
        have hne2 : shiftLeftTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val = 2 * i.val + 1 := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne3 : shiftRightTok p q k.val ≠ shiftLeftTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val + 1 = 2 * i.val := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne4 : shiftRightTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          exact hki (Fin.ext (by nlinarith))
        rw [Function.update_of_ne hki]
        cases hσ : σ k
        · simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · simp [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
    · rw [hypercubeSwapFun_apply_right hq hMp (Function.update σ i (!σ i)) k,
        hypercubeSwapFun_apply_right hq hMp σ k]
      by_cases hki : k = i
      · subst hki
        cases hσ : σ k <;> simp [Function.update_self]
      · have hne1 : shiftLeftTok p q k.val ≠ shiftLeftTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftLeftTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          exact hki (Fin.ext (by nlinarith))
        have hne2 : shiftLeftTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val = 2 * i.val + 1 := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne3 : shiftRightTok p q k.val ≠ shiftLeftTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val + 1 = 2 * i.val := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne4 : shiftRightTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq; have hv := congrArg ZMod.val heq; unfold shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          exact hki (Fin.ext (by nlinarith))
        rw [Function.update_of_ne hki]
        cases hσ : σ k
        · simp [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
        · simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · push Not at h
    rw [hypercubeSwapFun_apply_other hMp _ h, hypercubeSwapFun_apply_other hMp _ h,
      Equiv.swap_apply_of_ne_of_ne (h i).1 (h i).2]

private theorem shift_disagree_geometry
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p) :
    (∀ k : Fin (p / (4 * q)),
      (disagreeSet
        (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
        (foldedTarget p q)).card = 4 * q) ∧
    (∀ j k : Fin (p / (4 * q)), j ≠ k →
      Disjoint
        (disagreeSet
          (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q j.val) (shiftRightTok p q j.val)) 1)
          (foldedTarget p q))
        (disagreeSet
          (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
          (foldedTarget p q))) ∧
    (∀ (k : Fin (p / (4 * q))) (x : ZMod p × ZMod p),
      x ∈ disagreeSet
        (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
        (foldedTarget p q) →
      (x.1 = shiftLeftTok p q k.val ∨ x.1 = shiftRightTok p q k.val) ∧
        (∀ j : Fin (p / (4 * q)),
          x.2 ≠ shiftLeftTok p q j.val ∧ x.2 ≠ shiftRightTok p q j.val) ∨
      (x.2 = shiftLeftTok p q k.val ∨ x.2 = shiftRightTok p q k.val) ∧
        (∀ j : Fin (p / (4 * q)),
          x.1 ≠ shiftLeftTok p q j.val ∧ x.1 ≠ shiftRightTok p q j.val)) := by
  let M : ℕ := p / (4 * q)
  let D : Fin M → Finset (ZMod p × ZMod p) := fun k =>
    disagreeSet
      (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
      (foldedTarget p q)
  change (∀ k : Fin M, (D k).card = 4 * q) ∧
    (∀ j k : Fin M, j ≠ k → Disjoint (D j) (D k)) ∧
    (∀ (k : Fin M) (x : ZMod p × ZMod p), x ∈ D k →
      (x.1 = shiftLeftTok p q k.val ∨ x.1 = shiftRightTok p q k.val) ∧
        (∀ j : Fin M, x.2 ≠ shiftLeftTok p q j.val ∧ x.2 ≠ shiftRightTok p q j.val) ∨
      (x.2 = shiftLeftTok p q k.val ∨ x.2 = shiftRightTok p q k.val) ∧
        (∀ j : Fin M, x.1 ≠ shiftLeftTok p q j.val ∧ x.1 ≠ shiftRightTok p q j.val))
  have hqpos : 0 < q := hq.pos
  have hqp : q < p := by omega
  have hndvd : ¬ (q ∣ p) := not_dvd_of_prime_lt p q hp hq hqp
  have h4M : 4 * M * q ≤ p := by
    have h := Nat.div_mul_le_self p (4 * q)
    dsimp only [M]
    linarith
  have h2M : 2 * M * q ≤ p := by nlinarith
  have htok_val : ∀ k : Fin M,
      (shiftLeftTok p q k.val).val = 2 * k.val * q ∧
      (shiftRightTok p q k.val).val = (2 * k.val + 1) * q ∧
      shiftRightTok p q k.val = shiftLeftTok p q k.val + (q : ZMod p) ∧
      shiftLeftTok p q k.val ≠ shiftRightTok p q k.val := by
    intro k
    have hlt1 : 2 * k.val * q < p := lt_of_lt_of_le (by nlinarith [k.isLt]) h2M
    have hlt2 : (2 * k.val + 1) * q < p := lt_of_lt_of_le (by nlinarith [k.isLt]) h2M
    have hv1 : (shiftLeftTok p q k.val).val = 2 * k.val * q := by
      unfold shiftLeftTok; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have hv2 : (shiftRightTok p q k.val).val = (2 * k.val + 1) * q := by
      unfold shiftRightTok; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
    refine ⟨hv1, hv2, ?_, ?_⟩
    · unfold shiftLeftTok shiftRightTok; push_cast; ring
    · intro h; have hv := congrArg ZMod.val h; rw [hv1, hv2] at hv; nlinarith
  have htok_small : ∀ (j : Fin M) (x : ZMod p),
      x = shiftLeftTok p q j.val ∨ x = shiftRightTok p q j.val →
      q ∣ x.val ∧ x.val < 2 * M * q := by
    intro j x hx
    rcases hx with rfl | rfl
    · rw [(htok_val j).1]; exact ⟨⟨2 * j.val, by ring⟩, by nlinarith [j.isLt]⟩
    · rw [(htok_val j).2.1]; exact ⟨⟨2 * j.val + 1, by ring⟩, by nlinarith [j.isLt]⟩
  have htok_zero : ∀ (j k : Fin M) (u v : ZMod p),
      (u = shiftLeftTok p q j.val ∨ u = shiftRightTok p q j.val) →
      (v = shiftLeftTok p q k.val ∨ v = shiftRightTok p q k.val) →
      foldMod p q (u + v) = 0 := by
    intro j k u v hu hv
    obtain ⟨hdu, hlu⟩ := htok_small j u hu
    obtain ⟨hdv, hlv⟩ := htok_small k v hv
    exact foldMod_add_eq_zero_of_dvd_lt hdu hdv (by nlinarith)
  let W : Fin M → Finset (ZMod p) := fun k =>
    Finset.univ.filter (fun z : ZMod p =>
      foldMod p q (shiftRightTok p q k.val + z) ≠ foldMod p q (shiftLeftTok p q k.val + z))
  have hW_disj : ∀ (k j : Fin M) (z : ZMod p), z ∈ W k →
      z ≠ shiftLeftTok p q j.val ∧ z ≠ shiftRightTok p q j.val := by
    intro k j z hz
    have hne : foldMod p q (shiftRightTok p q k.val + z) ≠
        foldMod p q (shiftLeftTok p q k.val + z) := (Finset.mem_filter.mp hz).2
    constructor
    · rintro rfl
      exact hne ((htok_zero k j _ _ (Or.inr rfl) (Or.inl rfl)).trans
        (htok_zero k j _ _ (Or.inl rfl) (Or.inl rfl)).symm)
    · rintro rfl
      exact hne ((htok_zero k j _ _ (Or.inr rfl) (Or.inr rfl)).trans
        (htok_zero k j _ _ (Or.inl rfl) (Or.inr rfl)).symm)
  have hW_card : ∀ k : Fin M, (W k).card = q := by
    intro k
    have hA_eq :
        (Finset.univ.filter (fun z : ZMod p =>
            foldMod p q (shiftRightTok p q k.val + z) =
              foldMod p q (shiftLeftTok p q k.val + z))).card =
          (Finset.univ.filter (fun s : ZMod p =>
            foldMod p q (s + (q : ZMod p)) = foldMod p q s)).card := by
      refine Finset.card_bij (fun z _ => shiftLeftTok p q k.val + z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hs : shiftLeftTok p q k.val + z + (q : ZMod p) = shiftRightTok p q k.val + z := by
          rw [(htok_val k).2.2.1]; ring
        rw [hs]; exact hz.2
      · intro z₁ _ z₂ _ h; exact add_left_cancel h
      · intro s hs
        rw [Finset.mem_filter] at hs
        refine ⟨s - shiftLeftTok p q k.val, ?_, add_sub_cancel _ _⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : shiftRightTok p q k.val + (s - shiftLeftTok p q k.val) = s + (q : ZMod p) := by
          rw [(htok_val k).2.2.1]; ring
        have h2 : shiftLeftTok p q k.val + (s - shiftLeftTok p q k.val) = s := by ring
        rw [h1, h2]; exact hs.2
    have hqval : ((q : ZMod p)).val = q := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp]
    have hqne0 : (q : ZMod p) ≠ 0 := (zero_ne_q_zmod hq hqp).symm
    have hA_card : (Finset.univ.filter (fun z : ZMod p =>
        foldMod p q (shiftRightTok p q k.val + z) =
          foldMod p q (shiftLeftTok p q k.val + z))).card = p - q := by
      rw [hA_eq, card_foldMod_shift_agree p q hndvd (q : ZMod p), hqval]
      simp [hqne0]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (p := fun z : ZMod p =>
        foldMod p q (shiftRightTok p q k.val + z) = foldMod p q (shiftLeftTok p q k.val + z))
    rw [Finset.card_univ, ZMod.card, hA_card] at hpart
    change (p - q) + (W k).card = p at hpart
    omega
  have hD_eq : ∀ k : Fin M,
      D k = (W k).image (fun z => (shiftLeftTok p q k.val, z)) ∪
            (W k).image (fun z => (shiftRightTok p q k.val, z)) ∪
            (W k).image (fun z => (z, shiftLeftTok p q k.val)) ∪
            (W k).image (fun z => (z, shiftRightTok p q k.val)) := by
    intro k
    set a := shiftLeftTok p q k.val
    set b := shiftRightTok p q k.val
    have hab : a ≠ b := (htok_val k).2.2.2
    have hswap_a : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) a = b :=
      Equiv.swap_apply_left a b
    have hswap_b : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) b = a :=
      Equiv.swap_apply_right a b
    ext ⟨x, y⟩
    simp only [D, disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hne
      by_cases hxa : x = a
      · subst hxa
        by_cases hyab : y = a ∨ y = b
        · exfalso; apply hne
          rcases hyab with rfl | rfl
          · simp only [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a,
              Equiv.Perm.one_apply]
            exact (htok_zero k k _ _ (Or.inr rfl) (Or.inr rfl)).trans
              (htok_zero k k _ _ (Or.inl rfl) (Or.inl rfl)).symm
          · simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a, hswap_b,
              add_comm]
        · push Not at hyab
          left; left; left
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, rfl, rfl⟩
          have hswy : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) y = y :=
            Equiv.swap_apply_of_ne_of_ne hyab.1 hyab.2
          simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a, hswy,
            a, b] using hne
      · by_cases hxb : x = b
        · subst hxb
          by_cases hyab : y = a ∨ y = b
          · exfalso; apply hne
            rcases hyab with rfl | rfl
            · simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a, hswap_b,
                add_comm]
            · simp only [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_b,
                Equiv.Perm.one_apply]
              exact (htok_zero k k _ _ (Or.inl rfl) (Or.inl rfl)).trans
                (htok_zero k k _ _ (Or.inr rfl) (Or.inr rfl)).symm
          · push Not at hyab
            left; left; right
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, rfl, rfl⟩
            have hswy : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) y = y :=
              Equiv.swap_apply_of_ne_of_ne hyab.1 hyab.2
            have hne' : foldMod p q (a + y) ≠ foldMod p q (b + y) := by
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_b,
                hswy] using hne
            exact hne'.symm
        · by_cases hya : y = a
          · subst hya
            left; right
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, rfl, rfl⟩
            have hswx : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) x = x :=
              Equiv.swap_apply_of_ne_of_ne hxa hxb
            simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a, hswx,
              add_comm, a, b] using hne
          · by_cases hyb : y = b
            · subst hyb
              right
              refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, rfl, rfl⟩
              have hswx : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) x = x :=
                Equiv.swap_apply_of_ne_of_ne hxa hxb
              have hne' : foldMod p q (a + x) ≠ foldMod p q (b + x) := by
                simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_b, hswx,
                  add_comm] using hne
              exact hne'.symm
            · exfalso; apply hne
              have hswx : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) x = x :=
                Equiv.swap_apply_of_ne_of_ne hxa hxb
              have hswy : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) y = y :=
                Equiv.swap_apply_of_ne_of_ne hya hyb
              simp [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswx, hswy]
    · rintro (((⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩) | ⟨z, hz, rfl, rfl⟩) | ⟨z, hz, rfl, rfl⟩)
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2
        simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a, hswz,
          a, b] using hne
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2.symm
        simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_b, hswz,
          a, b] using hne
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2
        simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_a, hswz,
          add_comm, a, b] using hne
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2.symm
        simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap, hswap_b, hswz,
          add_comm, a, b] using hne
  have hchar : ∀ (k : Fin M) (x : ZMod p × ZMod p), x ∈ D k →
      (x.1 = shiftLeftTok p q k.val ∨ x.1 = shiftRightTok p q k.val) ∧
        (∀ j : Fin M, x.2 ≠ shiftLeftTok p q j.val ∧ x.2 ≠ shiftRightTok p q j.val) ∨
      (x.2 = shiftLeftTok p q k.val ∨ x.2 = shiftRightTok p q k.val) ∧
        (∀ j : Fin M, x.1 ≠ shiftLeftTok p q j.val ∧ x.1 ≠ shiftRightTok p q j.val) := by
    intro k x hx
    rw [hD_eq k] at hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨Or.inl rfl, fun j => hW_disj k j z hz⟩
    · exact Or.inl ⟨Or.inr rfl, fun j => hW_disj k j z hz⟩
    · exact Or.inr ⟨Or.inl rfl, fun j => hW_disj k j z hz⟩
    · exact Or.inr ⟨Or.inr rfl, fun j => hW_disj k j z hz⟩
  refine ⟨?_, ?_, hchar⟩
  · intro k
    set a := shiftLeftTok p q k.val
    set b := shiftRightTok p q k.val
    have hab : a ≠ b := (htok_val k).2.2.2
    let S1 := (W k).image (fun z => (a, z))
    let S2 := (W k).image (fun z => (b, z))
    let S3 := (W k).image (fun z => (z, a))
    let S4 := (W k).image (fun z => (z, b))
    have hS1 : S1.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hW_card k]
    have hS2 : S2.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hW_card k]
    have hS3 : S3.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hW_card k]
    have hS4 : S4.card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hW_card k]
    have h12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hab (Prod.mk.inj heq).1.symm
    have h13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro x h1 h3
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h3
      exact (hW_disj k k z hz).1 (Prod.mk.inj heq).1
    have h14 : Disjoint S1 S4 := by
      rw [Finset.disjoint_left]; intro x h1 h4
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h4
      exact (hW_disj k k z hz).2 (Prod.mk.inj heq).2.symm
    have h23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro x h2 h3
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h3
      exact (hW_disj k k z hz).1 (Prod.mk.inj heq).2.symm
    have h24 : Disjoint S2 S4 := by
      rw [Finset.disjoint_left]; intro x h2 h4
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h4
      exact (hW_disj k k z hz).2 (Prod.mk.inj heq).2.symm
    have h34 : Disjoint S3 S4 := by
      rw [Finset.disjoint_left]; intro x h3 h4
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h3
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h4
      exact hab (Prod.mk.inj heq).2.symm
    rw [hD_eq k,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12, hS1, hS2, hS3, hS4]
    omega
  · intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    have hj_ne_k : ∀ (u : ZMod p),
        (u = shiftLeftTok p q j.val ∨ u = shiftRightTok p q j.val) →
        (u = shiftLeftTok p q k.val ∨ u = shiftRightTok p q k.val) → False := by
      intro u hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with heq | heq
      · have hv := congrArg ZMod.val heq
        rw [(htok_val j).1, (htok_val k).1] at hv
        exact hjk (Fin.ext (by nlinarith))
      · have hv := congrArg ZMod.val heq
        rw [(htok_val j).1, (htok_val k).2.1] at hv
        have hdiv : 2 * j.val = 2 * k.val + 1 := Nat.eq_of_mul_eq_mul_right hqpos hv
        omega
      · have hv := congrArg ZMod.val heq
        rw [(htok_val j).2.1, (htok_val k).1] at hv
        have hdiv : 2 * j.val + 1 = 2 * k.val := Nat.eq_of_mul_eq_mul_right hqpos hv
        omega
      · have hv := congrArg ZMod.val heq
        rw [(htok_val j).2.1, (htok_val k).2.1] at hv
        exact hjk (Fin.ext (by nlinarith))
    rcases hchar j x hxj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
      rcases hchar k x hxk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · exact hj_ne_k x.1 hj1 hk1
    · rcases hj1 with h1 | h1
      · exact (hk2 j).1 h1
      · exact (hk2 j).2 h1
    · rcases hk1 with h1 | h1
      · exact (hj2 k).1 h1
      · exact (hj2 k).2 h1
    · exact hj_ne_k x.2 hj1 hk1

omit [NeZero q] in
private theorem iid_avoid_disjoint_sets_prob_ge_half
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p)
    {n : ℕ}
    (hn_small : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) *
      Real.log ((p : ℝ) / (8 * (q : ℝ))))
    (E : Fin (p / (4 * q)) → Finset (ZMod p × ZMod p))
    (hcard : ∀ k, (E k).card = 4 * q)
    (hdisj : ∀ j k, j ≠ k → Disjoint (E j) (E k)) :
    ENNReal.ofReal (1 / 2) ≤
      uniformOn (Set.univ : Set (Fin n → ZMod p × ZMod p))
        {x | ∃ k : Fin (p / (4 * q)), ∀ i : Fin n, x i ∉ E k} := by
  let M : ℕ := p / (4 * q)
  have hM4 : 4 ≤ M := by
    dsimp only [M]
    exact (Nat.le_div_iff_mul_le (by have := hq.pos; omega)).mpr (by omega)
  have hqpos : 0 < q := hq.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hN_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp.pos hp.pos)
  let Ω : Finset (Fin n → ZMod p × ZMod p) := Finset.univ
  have hΩ_card : Ω.card = (p * p) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, hXcard, Fintype.card_fin]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]
    exact Nat.cast_pos.mpr (pow_pos (Nat.mul_pos hp.pos hp.pos) n)
  let avoid : Fin M → (Fin n → ZMod p × ZMod p) → Prop := fun k x => ∀ i : Fin n, x i ∉ E k
  let W : (Fin n → ZMod p × ZMod p) → ℕ :=
    fun x => (Finset.univ.filter (fun k : Fin M => avoid k x)).card
  have hfrac_avoid : ∀ F : Finset (ZMod p × ZMod p),
      ((Ω.filter (fun x => ∀ i : Fin n, x i ∉ F)).card : ℝ) / (Ω.card : ℝ) =
        (1 - (F.card : ℝ) / ((p * p : ℕ) : ℝ)) ^ n := by
    intro F
    have hcnt : (Ω.filter (fun x => ∀ i : Fin n, x i ∉ F)).card = (p * p - F.card) ^ n := by
      have heq : Fintype.card {x : Fin n → ZMod p × ZMod p // ∀ i, x i ∉ F} =
          Fintype.card (Fin n → {z : ZMod p × ZMod p // z ∉ F}) :=
        Fintype.card_congr
          { toFun := fun x i => ⟨x.1 i, x.2 i⟩
            invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [show (Ω.filter (fun x => ∀ i : Fin n, x i ∉ F)).card =
            Fintype.card {x : Fin n → ZMod p × ZMod p // ∀ i, x i ∉ F} by
          rw [Fintype.card_subtype],
        heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_coe, hXcard]
    have hF_le : F.card ≤ p * p := by
      calc F.card ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_le_univ _
        _ = p * p := by rw [Finset.card_univ, hXcard]
    rw [hcnt, hΩ_card, Nat.cast_pow, Nat.cast_pow, ← div_pow, Nat.cast_sub hF_le, sub_div,
      div_self hN_pos.ne']
  let q_prob : ℝ := (1 - ((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ n
  have hsingle : ∀ k : Fin M,
      ((Ω.filter (fun x => avoid k x)).card : ℝ) / (Ω.card : ℝ) = q_prob := by
    intro k; rw [hfrac_avoid (E k), hcard k]
  have hpair : ∀ j k : Fin M, j ≠ k →
      ((Ω.filter (fun x => avoid j x ∧ avoid k x)).card : ℝ) / (Ω.card : ℝ) ≤ q_prob ^ 2 := by
    intro j k hjk
    have heq : Ω.filter (fun x => avoid j x ∧ avoid k x) =
        Ω.filter (fun x => ∀ i, x i ∉ E j ∪ E k) := by
      ext x
      simp only [Finset.mem_filter, avoid, Finset.mem_union, not_or]
      exact ⟨fun ⟨hx, h1, h2⟩ => ⟨hx, fun i => ⟨h1 i, h2 i⟩⟩,
        fun ⟨hx, h⟩ => ⟨hx, fun i => (h i).1, fun i => (h i).2⟩⟩
    have hucard : (E j ∪ E k).card = 8 * q := by
      rw [Finset.card_union_of_disjoint (hdisj j k hjk), hcard j, hcard k]; omega
    rw [heq, hfrac_avoid (E j ∪ E k), hucard]
    dsimp only [q_prob]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    have hbase_nn : 0 ≤ 1 - ((8 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one hN_pos]
      have h8le : 8 * q ≤ p * p := by nlinarith
      exact_mod_cast h8le
    refine pow_le_pow_left₀ hbase_nn ?_ n
    have hsq : (1 - ((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ 2 =
        1 - ((8 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) +
          (((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) ^ 2 := by
      push_cast; ring
    linarith [sq_nonneg (((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ))]
  let μ : ℝ := (M : ℝ) * q_prob
  have hsum1 : ∑ x ∈ Ω, (W x : ℝ) = (Ω.card : ℝ) * μ := by
    have h1 : ∑ x ∈ Ω, (W x : ℝ) =
        ∑ k : Fin M, ((Ω.filter (fun x => avoid k x)).card : ℝ) := by
      have hW_ind : ∀ x, (W x : ℝ) = ∑ k : Fin M, (if avoid k x then (1 : ℝ) else 0) :=
        fun x => by dsimp only [W]; rw [Finset.sum_boole]
      simp_rw [hW_ind]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_boole]
    rw [h1]
    have hterm : ∀ k : Fin M, ((Ω.filter (fun x => avoid k x)).card : ℝ) = (Ω.card : ℝ) * q_prob := by
      intro k; have hs := hsingle k; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [μ]; ring
  have hsum2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) ≤ (Ω.card : ℝ) * (μ + μ ^ 2) := by
    have h2 : ∑ x ∈ Ω, ((W x : ℝ) ^ 2) =
        ∑ j : Fin M, ∑ k : Fin M, ((Ω.filter (fun x => avoid j x ∧ avoid k x)).card : ℝ) := by
      have hWsq : ∀ x, (W x : ℝ) ^ 2 =
          ∑ j : Fin M, ∑ k : Fin M, (if avoid j x ∧ avoid k x then (1 : ℝ) else 0) := by
        intro x
        have hW_ind : (W x : ℝ) = ∑ j : Fin M, (if avoid j x then (1 : ℝ) else 0) := by
          dsimp only [W]; rw [Finset.sum_boole]
        rw [sq, hW_ind, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by
          by_cases hj : avoid j x <;> by_cases hk : avoid k x <;> simp [hj, hk]
      simp_rw [hWsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_boole]
    rw [h2]
    have hinner : ∀ j : Fin M,
        ∑ k : Fin M, ((Ω.filter (fun x => avoid j x ∧ avoid k x)).card : ℝ) ≤
          (Ω.card : ℝ) * (q_prob + (M : ℝ) * q_prob ^ 2) := by
      intro j
      have hterm : ∀ k : Fin M,
          ((Ω.filter (fun x => avoid j x ∧ avoid k x)).card : ℝ) ≤
            (if k = j then (Ω.card : ℝ) * q_prob else (Ω.card : ℝ) * q_prob ^ 2) := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, and_self]
          have hs := hsingle k; rw [div_eq_iff hΩ_pos.ne'] at hs; linarith
        · simp only [hkj, ↓reduceIte]
          have hpv := hpair j k (Ne.symm hkj); rw [div_le_iff₀ hΩ_pos] at hpv; linarith
      calc ∑ k : Fin M, ((Ω.filter (fun x => avoid j x ∧ avoid k x)).card : ℝ)
          ≤ ∑ k : Fin M, (if k = j then (Ω.card : ℝ) * q_prob else (Ω.card : ℝ) * q_prob ^ 2) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ ≤ ∑ k : Fin M, ((if k = j then (Ω.card : ℝ) * q_prob else 0) +
              (Ω.card : ℝ) * q_prob ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hkj : k = j
            · simp only [hkj, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
            · simp only [hkj, ↓reduceIte, zero_add, le_refl]
        _ = (∑ k : Fin M, if k = j then (Ω.card : ℝ) * q_prob else 0) +
              ∑ _k : Fin M, (Ω.card : ℝ) * q_prob ^ 2 := Finset.sum_add_distrib
        _ = (Ω.card : ℝ) * q_prob + (M : ℝ) * ((Ω.card : ℝ) * q_prob ^ 2) := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
              nsmul_eq_mul]
            congr 2
            exact_mod_cast (Finset.card_univ (α := Fin M)).trans (Fintype.card_fin M)
        _ = (Ω.card : ℝ) * (q_prob + (M : ℝ) * q_prob ^ 2) := by ring
    calc ∑ j : Fin M, ∑ k : Fin M, ((Ω.filter (fun x => avoid j x ∧ avoid k x)).card : ℝ)
        ≤ ∑ _j : Fin M, (Ω.card : ℝ) * (q_prob + (M : ℝ) * q_prob ^ 2) :=
          Finset.sum_le_sum fun j _ => hinner j
      _ = (M : ℝ) * ((Ω.card : ℝ) * (q_prob + (M : ℝ) * q_prob ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * (μ + μ ^ 2) := by dsimp only [μ]; ring
  have hμ_ge2 : 2 ≤ μ := by
    have hM_ge_div : (p : ℝ) / (8 * (q : ℝ)) ≤ (M : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hdiv : p < (M + 1) * (4 * q) := by
        dsimp only [M]
        have h := Nat.lt_div_mul_add (a := p) (b := 4 * q) (by omega)
        linarith
      have h2M_ge : M + 1 ≤ 2 * M := by omega
      have hnat : p ≤ 8 * M * q := by nlinarith
      have hR : (p : ℝ) ≤ 8 * (M : ℝ) * (q : ℝ) := by exact_mod_cast hnat
      linarith
    have hn_logM : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) * Real.log (M : ℝ) := by
      refine hn_small.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hM_ge_div) (by positivity)
    have hq_ge : Real.exp (-8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ q_prob := by
      have hx_half : ((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hN_pos (by norm_num)]
        have h8le : 8 * q ≤ p * p := by nlinarith
        have h8R : 8 * (q : ℝ) ≤ (p : ℝ) * (p : ℝ) := by exact_mod_cast h8le
        push_cast; linarith
      have hexp1 := exp_neg_two_mul_le_one_sub'
        (x := ((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) (by positivity) hx_half
      have harg_eq : -2 * (((4 * q : ℕ) : ℝ) / ((p * p : ℕ) : ℝ)) =
          -8 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by push_cast; ring
      rw [harg_eq] at hexp1
      calc Real.exp (-8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ)))
          = (Real.exp (-8 * (q : ℝ) / ((p : ℝ) * (p : ℝ)))) ^ n := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ q_prob := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 n
    have harg : -((1 / 2 : ℝ) * Real.log (M : ℝ)) ≤
        -8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
      have h1 : 8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (M : ℝ) := by
        rw [div_le_iff₀ (mul_pos hp_pos hp_pos)]
        have hmul := mul_le_mul_of_nonneg_right hn_logM (by positivity : 0 ≤ 16 * (q : ℝ))
        have hcancel : ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) * Real.log (M : ℝ) * (16 * (q : ℝ)) =
            (p : ℝ) * (p : ℝ) * Real.log (M : ℝ) := by field_simp [hq_pos.ne']
        linarith
      have hneg : -8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ)) =
          -(8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ))) := by ring
      rw [hneg]; linarith
    have hq_sqrt : 1 / Real.sqrt (M : ℝ) ≤ q_prob := by
      calc 1 / Real.sqrt (M : ℝ)
          = Real.exp (-((1 / 2 : ℝ) * Real.log (M : ℝ))) := by
            rw [Real.exp_neg, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hM_pos,
              Real.sqrt_eq_rpow, one_div]
        _ ≤ Real.exp (-8 * (n : ℝ) * (q : ℝ) / ((p : ℝ) * (p : ℝ))) := Real.exp_le_exp.mpr harg
        _ ≤ q_prob := hq_ge
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have h4R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h4R
    calc (2 : ℝ) ≤ Real.sqrt (M : ℝ) := hsqrt_ge2
      _ = (M : ℝ) * (1 / Real.sqrt (M : ℝ)) := by
          have hsq := Real.mul_self_sqrt hM_pos.le
          have hspos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
          field_simp [hspos.ne']; linarith
      _ ≤ (M : ℝ) * q_prob := mul_le_mul_of_nonneg_left hq_sqrt hM_pos.le
  have hvar : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 ≤ (Ω.card : ℝ) * μ := by
    have hexpand : ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 =
        (∑ x ∈ Ω, (W x : ℝ) ^ 2) - 2 * μ * (∑ x ∈ Ω, (W x : ℝ)) + (Ω.card : ℝ) * μ ^ 2 := by
      have hpt : ∀ x, ((W x : ℝ) - μ) ^ 2 = (W x : ℝ) ^ 2 - 2 * μ * (W x : ℝ) + μ ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsum1]; linarith
  let Ωbad : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => W x = 0)
  let Ωgood : Finset (Fin n → ZMod p × ZMod p) := Ω.filter (fun x => 1 ≤ W x)
  have hpart_Ω : Ωbad.card + Ωgood.card = Ω.card := by
    have hnot : Ωgood = Ω.filter (fun x => ¬ W x = 0) := by
      ext x; simp only [Ωgood, Finset.mem_filter]
      exact ⟨fun ⟨hx, h1⟩ => ⟨hx, by omega⟩, fun ⟨hx, h0⟩ => ⟨hx, by omega⟩⟩
    rw [hnot]; exact Finset.card_filter_add_card_filter_not _
  have hcheb : (Ωbad.card : ℝ) * μ ^ 2 ≤ (Ω.card : ℝ) * μ := by
    calc (Ωbad.card : ℝ) * μ ^ 2
        = ∑ _x ∈ Ωbad, μ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ Ωbad, ((W x : ℝ) - μ) ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hw0 : W x = 0 := (Finset.mem_filter.mp hx).2
          rw [hw0, Nat.cast_zero]; ring
      _ ≤ ∑ x ∈ Ω, ((W x : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (Ω.card : ℝ) * μ := hvar
  have hhalf_good : (1 / 2 : ℝ) ≤ (Ωgood.card : ℝ) / (Ω.card : ℝ) := by
    have hbad2 : 2 * (Ωbad.card : ℝ) ≤ (Ω.card : ℝ) := by
      have h1 : (Ωbad.card : ℝ) * (2 * μ) ≤ (Ω.card : ℝ) * μ := by
        have h2μ : 2 * μ ≤ μ ^ 2 := by nlinarith
        exact (mul_le_mul_of_nonneg_left h2μ (Nat.cast_nonneg _)).trans hcheb
      nlinarith
    have hpartR : (Ωbad.card : ℝ) + (Ωgood.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hpart_Ω
    rw [le_div_iff₀ hΩ_pos]; linarith
  have hset_eq : {x : Fin n → ZMod p × ZMod p | ∃ k : Fin M, ∀ i : Fin n, x i ∉ E k} =
      (Ωgood : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Ωgood, Ω, Finset.mem_filter,
      Finset.mem_univ, true_and, W]
    constructor
    · rintro ⟨k, hk⟩
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    · intro h1
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1)
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  rw [hset_eq, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fun, hXcard,
    Fintype.card_fin, ← hΩ_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hΩ_pos]
  exact ENNReal.ofReal_le_ofReal hhalf_good

/-- **Multi-swap coupon-collector `Ω((p² / q) log (p / q))` IID lower bound (version-space
ambiguity):** for primes `q < p` with `16 * q ≤ p` and `n ≤ (p² / (16 * q)) * log (p / (8 * q))`,
with probability `≥ 1 / 2` under `foldedIidDatasetLaw`, a distinct hypothesis in
`foldedHypothesisClass p q` agrees 100% with the sample. -/
theorem folded_iid_multiSwap_log_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {n : ℕ}
    (hn_small : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) *
      Real.log ((p : ℝ) / (8 * (q : ℝ)))) :
    ENNReal.ofReal (1 / 2) ≤
      foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} := by
  let M : ℕ := p / (4 * q)
  obtain ⟨hD_card, hD_disj, _⟩ := shift_disagree_geometry hp hq h16
  let D : Fin M → Finset (ZMod p × ZMod p) := fun k =>
    disagreeSet
      (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
      (foldedTarget p q)
  let E : Fin M → Finset (ZMod p × ZMod p) := fun k =>
    (D k).image (fun z => (π_in z.1, π_in z.2))
  have hE_inj : Function.Injective (fun z : ZMod p × ZMod p => (π_in z.1, π_in z.2)) :=
    fun z₁ z₂ h => Prod.ext (π_in.injective (Prod.mk.inj h).1) (π_in.injective (Prod.mk.inj h).2)
  have hE_card : ∀ k : Fin M, (E k).card = 4 * q := fun k => by
    rw [Finset.card_image_of_injective _ hE_inj, hD_card k]
  have hE_disj : ∀ j k : Fin M, j ≠ k → Disjoint (E j) (E k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hxj
    obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp hxk
    have hzz : z₂ = z₁ := hE_inj heq
    subst hzz
    exact Finset.disjoint_left.mp (hD_disj j k hjk) hz₁ hz₂
  have hE_eq : ∀ k : Fin M,
      E k = disagreeSet
        (relabelFoldedTarget
          (π_in * Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) π_out)
        (relabelFoldedTarget π_in π_out) := by
    intro k
    ext ⟨a, b⟩
    simp only [E, D, Finset.mem_image, disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, y⟩, hne, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      intro heq
      apply hne
      have h1 : relabelFoldedTarget
          (π_in * Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) π_out
          (π_in x, π_in y) =
          π_out (relabelFoldedTarget
            (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1 (x, y)) := by
        simp [relabelFoldedTarget, Equiv.Perm.mul_def]
      have h2 : relabelFoldedTarget π_in π_out (π_in x, π_in y) =
          π_out (foldedTarget p q (x, y)) := by simp [relabelFoldedTarget]
      rw [h1, h2] at heq
      exact π_out.injective heq
    · intro hne
      refine ⟨(π_in.symm a, π_in.symm b), ?_, by simp⟩
      intro heq
      apply hne
      have h1 : relabelFoldedTarget
          (π_in * Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) π_out (a, b) =
          π_out (relabelFoldedTarget
            (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1
            (π_in.symm a, π_in.symm b)) := by
        simp [relabelFoldedTarget, Equiv.Perm.mul_def]
      have h2 : relabelFoldedTarget π_in π_out (a, b) =
          π_out (foldedTarget p q (π_in.symm a, π_in.symm b)) := rfl
      rw [h1, h2, heq]
  have hpre : {x : Fin n → ZMod p × ZMod p | ∃ k : Fin M, ∀ i : Fin n, x i ∉ E k} ⊆
      (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ relabelFoldedTarget π_in π_out ∧
          ∀ i, h (d i).1 = (d i).2} := by
    rintro x ⟨k, hk⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    let π_k := π_in * Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)
    have hne : relabelFoldedTarget π_k π_out ≠ relabelFoldedTarget π_in π_out := by
      intro heq
      have hempty : E k = ∅ := by
        rw [hE_eq k]
        ext z
        simp [disagreeSet, show relabelFoldedTarget
          (π_in * Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) π_out =
          relabelFoldedTarget π_in π_out from heq]
      have h0 : (E k).card = 0 := by rw [hempty]; simp
      have := hE_card k
      have := hq.pos
      omega
    refine ⟨relabelFoldedTarget π_k π_out, ⟨(π_k, π_out), rfl⟩, hne, fun i => ?_⟩
    have hnot := hk i
    rw [hE_eq k] at hnot
    by_contra hne_i
    exact hnot (by simpa [disagreeSet, π_k] using hne_i)
  rw [foldedIidDatasetLaw_eq_map, pi_uniformOn_eq_uniformOn,
    Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
  exact (iid_avoid_disjoint_sets_prob_ge_half hp hq h16 hn_small E hE_card hE_disj).trans
    (measure_mono hpre)

/-- **Algorithm-independent minimax `Ω((p² / q) log (p / q))` IID lower bound (hypercube Assouad
symmetrization):** for primes `q < p` with `16 * q ≤ p` and ANY sample size
`n ≤ (p² / (16 * q)) * log (p / (8 * q))`, EVERY estimator `A` suffers worst-case exact-recovery
error `≥ 1 / 4` and worst-case expected `0-1` risk `≥ q / p²` over `Equiv.Perm (ZMod p)`. -/
theorem folded_iid_multiSwap_minimax_log_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p)
    (π_out : Equiv.Perm (ZMod q))
    {n : ℕ}
    (hn_small : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) *
      Real.log ((p : ℝ) / (8 * (q : ℝ))))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π_in : Equiv.Perm (ZMod p),
        foldedIidDatasetLaw p q π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out} ∧
    ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
      ⨆ π_in : Equiv.Perm (ZMod p),
        ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
          ∂foldedIidDatasetLaw p q π_in π_out n := by
  have hqpos : 0 < q := hq.pos
  let M : ℕ := p / (4 * q)
  have h2M : 2 * M * q ≤ p := by
    have h := Nat.div_mul_le_self p (4 * q)
    dsimp only [M]; linarith
  obtain ⟨hD_card, hD_disj, hD_char⟩ := shift_disagree_geometry hp hq h16
  let D : Fin M → Finset (ZMod p × ZMod p) := fun k =>
    disagreeSet
      (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
      (foldedTarget p q)
  let τ : (Fin M → Bool) → Equiv.Perm (ZMod p) := hypercubePerm p q M hqpos h2M
  have hflip_disagree : ∀ (σ : Fin M → Bool) (k : Fin M) (x : ZMod p × ZMod p),
      relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out x ≠
        relabelFoldedTarget (τ σ) π_out x ↔ x ∈ D k := by
    intro σ k x
    have hupd := hypercubePerm_update_eq hqpos h2M σ k
    have hsymm_eq : (τ (Function.update σ k (!σ k))).symm =
        Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) * (τ σ).symm := by
      have h1 : ∀ σ' : Fin M → Bool, (τ σ').symm = τ σ' := fun _ => rfl
      rw [h1, h1]
      exact hupd
    have hmem_D : ∀ z : ZMod p × ZMod p, z ∈ D k ↔
        relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1 z ≠
          foldedTarget p q z := fun z => by simp [D, disagreeSet]
    have hmem_pres : ∀ z : ZMod p × ZMod p,
        ((τ σ).symm z.1, (τ σ).symm z.2) ∈ D k ↔ z ∈ D k := by
      have hdir : ∀ z : ZMod p × ZMod p, z ∈ D k → ((τ σ) z.1, (τ σ) z.2) ∈ D k := by
        rintro ⟨z₁, z₂⟩ hz
        rcases hD_char k (z₁, z₂) hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
        · dsimp only at hz1 hz2 ⊢
          have h2 : (τ σ) z₂ = z₂ := hypercubeSwapFun_apply_other h2M σ hz2
          rcases hz1 with rfl | rfl
          · rw [h2]
            change (hypercubeSwapFun p q M σ (shiftLeftTok p q k.val), z₂) ∈ D k
            rw [hypercubeSwapFun_apply_left hqpos h2M σ k]
            cases hσ : σ k
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hz
            · simp only [↓reduceIte, hmem_D]
              have hz' := (hmem_D _).mp hz
              have hne2 := hz2 k
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
                Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne2.1 hne2.2] using hz'.symm
          · rw [h2]
            change (hypercubeSwapFun p q M σ (shiftRightTok p q k.val), z₂) ∈ D k
            rw [hypercubeSwapFun_apply_right hqpos h2M σ k]
            cases hσ : σ k
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hz
            · simp only [↓reduceIte, hmem_D]
              have hz' := (hmem_D _).mp hz
              have hne2 := hz2 k
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
                Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne2.1 hne2.2] using hz'.symm
        · dsimp only at hz1 hz2 ⊢
          have h1 : (τ σ) z₁ = z₁ := hypercubeSwapFun_apply_other h2M σ hz2
          rcases hz1 with rfl | rfl
          · rw [h1]
            change (z₁, hypercubeSwapFun p q M σ (shiftLeftTok p q k.val)) ∈ D k
            rw [hypercubeSwapFun_apply_left hqpos h2M σ k]
            cases hσ : σ k
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hz
            · simp only [↓reduceIte, hmem_D]
              have hz' := (hmem_D _).mp hz
              have hne1 := hz2 k
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
                Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne1.1 hne1.2] using hz'.symm
          · rw [h1]
            change (z₁, hypercubeSwapFun p q M σ (shiftRightTok p q k.val)) ∈ D k
            rw [hypercubeSwapFun_apply_right hqpos h2M σ k]
            cases hσ : σ k
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hz
            · simp only [↓reduceIte, hmem_D]
              have hz' := (hmem_D _).mp hz
              have hne1 := hz2 k
              simpa [relabelFoldedTarget, foldedTarget, addTarget, Equiv.symm_swap,
                Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne1.1 hne1.2] using hz'.symm
      intro z
      have hsym : (τ σ).symm = τ σ := rfl
      rw [hsym]
      constructor
      · intro hz
        have hback := hdir ((τ σ) z.1, (τ σ) z.2) hz
        simpa [τ, hypercubePerm, hypercubeSwapFun_involutive hqpos h2M σ] using hback
      · exact hdir z
    rw [← hmem_pres x, hmem_D]
    simp only [relabelFoldedTarget, hsymm_eq, Equiv.Perm.mul_apply,
      Equiv.symm_swap, Equiv.Perm.one_apply]
    exact π_out.injective.ne_iff
  have hflip_count : ∀ (σ : Fin M → Bool) (k : Fin M),
      foldedDisagreeCount
        (relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out)
        (relabelFoldedTarget (τ σ) π_out) = 4 * q := by
    intro σ k
    have hset : disagreeSet
        (relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out)
        (relabelFoldedTarget (τ σ) π_out) = D k := by
      ext x; simp only [disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hflip_disagree σ k x
    unfold foldedDisagreeCount disagreeCount
    rw [hset, hD_card k]
  have hlaw_inv : ∀ (σ : Fin M → Bool) (k : Fin M) (d : Fin n → (ZMod p × ZMod p) × ZMod q),
      (∀ i : Fin n, (d i).1 ∉ D k) →
      foldedIidDatasetLaw p q (τ (Function.update σ k (!σ k))) π_out n {d} =
        foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
    intro σ k d hmiss
    rw [foldedIidDatasetLaw_eq_map, foldedIidDatasetLaw_eq_map,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    constructor <;> intro hx i
    · have hxi := hx i
      have hx1 : x i = (d i).1 := congrArg Prod.fst hxi
      have hx2 : relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out (x i) = (d i).2 :=
        congrArg Prod.snd hxi
      have hagree : relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out (x i) =
          relabelFoldedTarget (τ σ) π_out (x i) := by
        by_contra hne
        exact hmiss i (hx1 ▸ (hflip_disagree σ k (x i)).mp hne)
      exact Prod.ext hx1 (hagree ▸ hx2)
    · have hxi := hx i
      have hx1 : x i = (d i).1 := congrArg Prod.fst hxi
      have hx2 : relabelFoldedTarget (τ σ) π_out (x i) = (d i).2 := congrArg Prod.snd hxi
      have hagree : relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out (x i) =
          relabelFoldedTarget (τ σ) π_out (x i) := by
        by_contra hne
        exact hmiss i (hx1 ▸ (hflip_disagree σ k (x i)).mp hne)
      exact Prod.ext hx1 (hagree.symm ▸ hx2)
  let Dgood : Finset (Fin n → (ZMod p × ZMod p) × ZMod q) :=
    Finset.univ.filter (fun d => ∃ k : Fin M, ∀ i : Fin n, (d i).1 ∉ D k)
  have hprob_good : ∀ σ : Fin M → Bool,
      ENNReal.ofReal (1 / 2) ≤
        foldedIidDatasetLaw p q (τ σ) π_out n (Dgood : Set _) := by
    intro σ
    rw [foldedIidDatasetLaw_eq_map, pi_uniformOn_eq_uniformOn,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hpre : {x : Fin n → ZMod p × ZMod p | ∃ k : Fin M, ∀ i : Fin n, x i ∉ D k} ⊆
        (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelFoldedTarget (τ σ) π_out (x i))) ⁻¹'
          (Dgood : Set _) := by
      intro x hx; simpa [Dgood] using hx
    exact (iid_avoid_disjoint_sets_prob_ge_half hp hq h16 hn_small D hD_card hD_disj).trans
      (measure_mono hpre)
  have hhyper : ∀ (L : (ZMod p × ZMod p → ZMod q) → Equiv.Perm (ZMod p) → ℝ) (Δ : ℝ),
      0 < Δ →
      (∀ f σ k, Δ ≤ L f (τ σ) + L f (τ (Function.update σ k (!σ k)))) →
      ENNReal.ofReal (Δ / 2) * ENNReal.ofReal (1 / 2) ≤
        ⨆ π_in : Equiv.Perm (ZMod p),
          ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂foldedIidDatasetLaw p q π_in π_out n := by
    intro L Δ hΔ hsep
    set U : ℝ≥0∞ := ⨆ π_in : Equiv.Perm (ZMod p),
      ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂foldedIidDatasetLaw p q π_in π_out n
    have hlint : ∀ σ : Fin M → Bool,
        ∫⁻ d, ENNReal.ofReal (L (A d) (τ σ)) ∂foldedIidDatasetLaw p q (τ σ) π_out n =
          ∑ d : Fin n → (ZMod p × ZMod p) × ZMod q,
            ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} :=
      fun σ => lintegral_fintype _
    have hmeas_Dgood : ∀ σ : Fin M → Bool,
        foldedIidDatasetLaw p q (τ σ) π_out n (Dgood : Set _) =
          ∑ d ∈ Dgood, foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
      intro σ
      have hset : (Dgood : Set (Fin n → (ZMod p × ZMod p) × ZMod q)) =
          ⋃ d ∈ Dgood, ({d} : Set _) := by ext d; simp
      rw [hset, measure_biUnion_finset]
      · intro d₁ _ d₂ _ hne; exact Set.disjoint_singleton.mpr hne
      · intro d _; exact measurableSet_singleton d
    have hpair_d : ∀ d ∈ Dgood,
        ENNReal.ofReal Δ * ∑ σ : Fin M → Bool, foldedIidDatasetLaw p q (τ σ) π_out n {d} ≤
          2 * ∑ σ : Fin M → Bool,
            ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
      intro d hd
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hd).2
      let flip_k : Equiv.Perm (Fin M → Bool) :=
        { toFun := fun σ => Function.update σ k (!σ k)
          invFun := fun σ => Function.update σ k (!σ k)
          left_inv := fun σ => by
            ext j; by_cases hjk : j = k
            · subst hjk; simp [Function.update_self]
            · simp [Function.update_of_ne hjk]
          right_inv := fun σ => by
            ext j; by_cases hjk : j = k
            · subst hjk; simp [Function.update_self]
            · simp [Function.update_of_ne hjk] }
      have hbij :
          ∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ (flip_k σ))) *
                foldedIidDatasetLaw p q (τ (flip_k σ)) π_out n {d} =
            ∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} :=
        Equiv.sum_comp flip_k
          (fun σ => ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d})
      calc ENNReal.ofReal Δ * ∑ σ : Fin M → Bool, foldedIidDatasetLaw p q (τ σ) π_out n {d}
          = ∑ σ : Fin M → Bool, ENNReal.ofReal Δ * foldedIidDatasetLaw p q (τ σ) π_out n {d} :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ σ : Fin M → Bool,
              (ENNReal.ofReal (L (A d) (τ σ)) + ENNReal.ofReal (L (A d) (τ (flip_k σ)))) *
                foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ zero_le
            exact (ENNReal.ofReal_le_ofReal (hsep (A d) σ k)).trans ENNReal.ofReal_add_le
        _ = ∑ σ : Fin M → Bool,
              (ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} +
                ENNReal.ofReal (L (A d) (τ (flip_k σ))) *
                  foldedIidDatasetLaw p q (τ (flip_k σ)) π_out n {d}) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [add_mul,
              show foldedIidDatasetLaw p q (τ (flip_k σ)) π_out n {d} =
                  foldedIidDatasetLaw p q (τ σ) π_out n {d} from hlaw_inv σ k d hk]
        _ = (∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d}) +
            (∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ (flip_k σ))) *
                foldedIidDatasetLaw p q (τ (flip_k σ)) π_out n {d}) := Finset.sum_add_distrib
        _ = 2 * ∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
            rw [hbij, two_mul]
    let Nbits : ℕ := Fintype.card (Fin M → Bool)
    have hNbits_pos : 0 < Nbits := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
    have hNbits_ne0 : (Nbits : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNbits_pos.ne'
    have hNbits_top : (Nbits : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Nbits
    have h2Δ : 2 * ENNReal.ofReal (Δ / 2) = ENNReal.ofReal Δ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    have hkey : (2 * (Nbits : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * ENNReal.ofReal (1 / 2)) ≤
        (2 * (Nbits : ℝ≥0∞)) * U := by
      calc (2 * (Nbits : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * ENNReal.ofReal (1 / 2))
          = ENNReal.ofReal Δ * ((Nbits : ℝ≥0∞) * ENNReal.ofReal (1 / 2)) := by
            rw [show (2 * (Nbits : ℝ≥0∞)) * (ENNReal.ofReal (Δ / 2) * ENNReal.ofReal (1 / 2)) =
              (2 * ENNReal.ofReal (Δ / 2)) * ((Nbits : ℝ≥0∞) * ENNReal.ofReal (1 / 2)) by ring, h2Δ]
        _ = ENNReal.ofReal Δ * ∑ _σ : Fin M → Bool, ENNReal.ofReal (1 / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal Δ *
              ∑ σ : Fin M → Bool, foldedIidDatasetLaw p q (τ σ) π_out n (Dgood : Set _) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hprob_good σ) zero_le
        _ = ENNReal.ofReal Δ *
              ∑ σ : Fin M → Bool, ∑ d ∈ Dgood, foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
            simp_rw [hmeas_Dgood]
        _ = ∑ d ∈ Dgood,
              ENNReal.ofReal Δ * ∑ σ : Fin M → Bool, foldedIidDatasetLaw p q (τ σ) π_out n {d} := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ d ∈ Dgood,
              2 * ∑ σ : Fin M → Bool,
                ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} :=
            Finset.sum_le_sum hpair_d
        _ = 2 * ∑ d ∈ Dgood, ∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ d : Fin n → (ZMod p × ZMod p) × ZMod q, ∑ σ : Fin M → Bool,
              ENNReal.ofReal (L (A d) (τ σ)) * foldedIidDatasetLaw p q (τ σ) π_out n {d} :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset (Finset.subset_univ Dgood)) zero_le
        _ = 2 * ∑ σ : Fin M → Bool,
              ∫⁻ d, ENNReal.ofReal (L (A d) (τ σ)) ∂foldedIidDatasetLaw p q (τ σ) π_out n := by
            rw [Finset.sum_comm]; simp_rw [hlint]
        _ ≤ 2 * ∑ _σ : Fin M → Bool, U :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ =>
              le_iSup (fun π_in =>
                ∫⁻ d, ENNReal.ofReal (L (A d) π_in) ∂foldedIidDatasetLaw p q π_in π_out n) (τ σ))
              zero_le
        _ = (2 * (Nbits : ℝ≥0∞)) * U := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero two_ne_zero hNbits_ne0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hNbits_top)).mp hkey
  constructor
  · let L : (ZMod p × ZMod p → ZMod q) → Equiv.Perm (ZMod p) → ℝ :=
      fun f π_in => if f = relabelFoldedTarget π_in π_out then 0 else 1
    have hsep : ∀ f σ k, (1 : ℝ) ≤ L f (τ σ) + L f (τ (Function.update σ k (!σ k))) := by
      intro f σ k
      have hne : relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out ≠
          relabelFoldedTarget (τ σ) π_out := by
        intro heq
        have h0 : foldedDisagreeCount (relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out)
            (relabelFoldedTarget (τ σ) π_out) = 0 := by rw [heq, foldedDisagreeCount_self]
        rw [hflip_count σ k] at h0
        omega
      dsimp only [L]
      by_cases h1 : f = relabelFoldedTarget (τ σ) π_out
      · simp [h1, hne.symm]
      · split_ifs <;> norm_num
    have hres := hhyper L 1 zero_lt_one hsep
    have hmul : ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [hmul]
    refine hres.trans (iSup_mono fun π_in => ?_)
    have hind : (fun d => ENNReal.ofReal (L (A d) π_in)) =
        ({d | A d ≠ relabelFoldedTarget π_in π_out} : Set _).indicator 1 := by
      funext d; by_cases h1 : A d = relabelFoldedTarget π_in π_out <;> simp [L, h1]
    rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hsep : ∀ f σ k, 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        foldedDisagreeFrac f (relabelFoldedTarget (τ σ) π_out) +
          foldedDisagreeFrac f (relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out) := by
      intro f σ k
      have heq : foldedDisagreeFrac (relabelFoldedTarget (τ σ) π_out)
          (relabelFoldedTarget (τ (Function.update σ k (!σ k))) π_out) =
          4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
        rw [foldedDisagreeFrac_symm]; unfold foldedDisagreeFrac; rw [hflip_count σ k]; push_cast; rfl
      rw [← heq]
      exact foldedDisagreeFrac_triangle _ _ f
    have hres := hhyper (fun f π_in => foldedDisagreeFrac f (relabelFoldedTarget π_in π_out))
      (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) (by positivity) hsep
    have hmul : ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) =
        ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) / 2) * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rwa [← hmul] at hres

end SharpSampleLowerBounds

/-! ## Section 3: Task 1 & Task 2 Instantiations of `Theorems.{Limits,Generalization}.SymmetricLabelNoise` -/

section SymmetricLabelNoiseInstances

variable {p q : ℕ} [NeZero p] [NeZero q]

/-! ### 3A: Task 1 (`RelabelledModAdd`) under `Task.GuardedSymmetricLabelNoise` -/

omit q [NeZero q] in
/-- **Task 1 exact risk & excess risk under `Task.GuardedSymmetricLabelNoise`:**
directly instantiates `Theorems.Limits.SymmetricLabelNoise.{symLabelNoise_zeroOne_risk_eq, symLabelNoise_bayesRisk_eq}`. -/
theorem task1_symLabelNoise_exact_excessRisk
    (π : Equiv.Perm (ZMod p)) {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG : Task.GuardedSymmetricLabelNoise κ (relabelTarget π) η)
    (h : ZMod p × ZMod p → ZMod p) :
    StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        Limits.SymmetricLabelNoise.zeroOnePointLoss h =
      η.toReal * ((p : ℝ) - 1) / (p : ℝ) + (1 - η.toReal) * disagreeFrac h (relabelTarget π) ∧
    StatLean.StatisticalLearning.bestRisk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        {g : ZMod p × ZMod p → ZMod p | Measurable g}
        Limits.SymmetricLabelNoise.zeroOnePointLoss =
      η.toReal * ((p : ℝ) - 1) / (p : ℝ) ∧
    StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        Limits.SymmetricLabelNoise.zeroOnePointLoss h -
      StatLean.StatisticalLearning.bestRisk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        {g : ZMod p × ZMod p → ZMod p | Measurable g}
        Limits.SymmetricLabelNoise.zeroOnePointLoss =
      (1 - η.toReal) * disagreeFrac h (relabelTarget π) := by
  have hcard : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by rw [ZMod.card]
  have hr := Limits.SymmetricLabelNoise.symLabelNoise_zeroOne_risk_eq hG h
  have hb := Limits.SymmetricLabelNoise.symLabelNoise_bayesRisk_eq hG
  rw [hcard] at hr hb
  change StatLean.StatisticalLearning.risk
      ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
      Limits.SymmetricLabelNoise.zeroOnePointLoss h =
    η.toReal * ((p : ℝ) - 1) / (p : ℝ) + (1 - η.toReal) * disagreeFrac h (relabelTarget π) at hr
  refine ⟨hr, hb, ?_⟩
  rw [hr, hb]; ring

omit q [NeZero q] in
/-- **Task 1 ERM PAC bound under `Task.GuardedSymmetricLabelNoise` (`η < 1`):**
directly instantiates `Theorems.Generalization.SymmetricLabelNoise.symLabelNoise_minEmpErr_pac_bound`. -/
theorem task1_symLabelNoise_erm_pac_bound
    (π : Equiv.Perm (ZMod p)) {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG : Task.GuardedSymmetricLabelNoise κ (relabelTarget π) η) (hη : η < 1)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p))
    (herm_mem : ∀ d, erm d ∈ relabelHypothesisClass p)
    (herm_min : ∀ d, ∀ h ∈ relabelHypothesisClass p,
      StatLean.StatisticalLearning.empRisk Limits.SymmetricLabelNoise.zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk Limits.SymmetricLabelNoise.zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ) n
        {d | ε < disagreeFrac (erm d) (relabelTarget π)} ≤
      ENNReal.ofReal
        (2 * ((Nat.factorial p / Nat.totient p : ℕ) : ℝ) *
          Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)) := by
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  have hmem_iff : ∀ h : ZMod p × ZMod p → ZMod p, h ∈ H ↔ h ∈ relabelHypothesisClass p := fun h => by
    simp [H, relabelHypothesisClass, Set.mem_range]
  have hH_card : H.card = Nat.factorial p / Nat.totient p := by
    have himg : H.card = Nat.card (relabelHypothesisClass p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext h; simpa using hmem_iff h
    rw [himg, card_relabelHypothesisClass p]
  have hpac := Generalization.SymmetricLabelNoise.symLabelNoise_minEmpErr_pac_bound hG hη H
    ((hmem_iff _).mpr ⟨π, rfl⟩) hn hε erm
    (fun d => (hmem_iff _).mpr (herm_mem d))
    (fun d h hh => herm_min d h ((hmem_iff h).mp hh))
  rwa [hH_card] at hpac

omit q [NeZero q] in
/-- **Task 1 KL Le Cam `Ω(η / (1 - η)²)` minimax lower bound under `Task.GuardedSymmetricLabelNoise`:**
directly instantiates `Theorems.Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_lower_bound`. -/
theorem task1_symLabelNoise_leCam_lower_bound
    (hp5 : 5 ≤ p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v)
    {κ₁ κ₂ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG₁ : Task.GuardedSymmetricLabelNoise κ₁ (relabelTarget π) η)
    (hG₂ : Task.GuardedSymmetricLabelNoise κ₂ (relabelTarget (Equiv.swap u v * π)) η)
    (hη_pos : 0 < η) {n : ℕ}
    (hn_small : (n : ℝ) * (12 * (1 - η.toReal) ^ 2) ≤ η.toReal)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (1 / 4) ≤
      max (StatLean.StatisticalLearning.sampleLaw
            ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁) n
            {d | A d ≠ relabelTarget π})
          (StatLean.StatisticalLearning.sampleLaw
            ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂) n
            {d | A d ≠ relabelTarget (Equiv.swap u v * π)}) ∧
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (Equiv.swap u v * π)))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂) n) ∧
    ENNReal.ofReal ((1 - η.toReal) * ((p - 4 : ℕ) : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (relabelTarget π))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (relabelTarget (Equiv.swap u v * π)))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂) n) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  have h1η_nn : 0 ≤ 1 - η.toReal := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rw [ENNReal.toReal_one] at h; linarith
  have hdis_ge_cnt : 2 * (p - 4) ≤ disagreeCount (relabelTarget (Equiv.swap u v * π)) (relabelTarget π) :=
    disagreeCount_swap_mul_ge π huv
  have hne : relabelTarget π ≠ relabelTarget (Equiv.swap u v * π) := by
    intro heq
    have h0 : disagreeCount (relabelTarget (Equiv.swap u v * π)) (relabelTarget π) = 0 := by
      rw [heq]; simp [disagreeCount, disagreeSet]
    omega
  have hdis_le : disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) ≤ 6 / (p : ℝ) := by
    rw [disagreeFrac_symm]; exact disagreeFrac_swap_mul_le π u v
  have hdis_ge : 2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) := by
    rw [disagreeFrac_symm]; exact disagreeFrac_swap_mul_ge π huv
  have hkl_small : (n : ℝ) * ((Fintype.card (ZMod p) : ℝ) / η.toReal) *
      (1 - η.toReal) ^ 2 *
      Limits.SymmetricLabelNoise.disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) ≤
      1 / 2 := by
    rw [ZMod.card]
    calc (n : ℝ) * ((p : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 *
            disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π))
        ≤ (n : ℝ) * ((p : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * (6 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hdis_le (by positivity)
      _ = ((n : ℝ) * (12 * (1 - η.toReal) ^ 2)) / (2 * η.toReal) := by
          field_simp [hp_pos.ne', hηR_pos.ne']; ring
      _ ≤ η.toReal / (2 * η.toReal) := div_le_div_of_nonneg_right hn_small (by positivity)
      _ = 1 / 2 := by field_simp [hηR_pos.ne']
  have hlc := Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_lower_bound
    hG₁ hG₂ hη_pos hne hkl_small A
  refine ⟨hlc.1, ?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal ?_).trans hlc.2.1
    have h1 : ((p - 4 : ℕ) : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
        (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right hdis_ge (by norm_num)
  · refine (ENNReal.ofReal_le_ofReal ?_).trans hlc.2.2
    have h1 : (1 - η.toReal) * ((p - 4 : ℕ) : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
        (1 - η.toReal) * (2 * ((p - 4 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdis_ge h1η_nn) (by norm_num)

/-! ### 3B: Task 2 (`FoldedModAdd`) under `Task.GuardedSymmetricLabelNoise` -/

/-- **Task 2 exact risk & excess risk under `Task.GuardedSymmetricLabelNoise`:**
directly instantiates `Theorems.Limits.SymmetricLabelNoise.{symLabelNoise_zeroOne_risk_eq, symLabelNoise_bayesRisk_eq}`. -/
theorem task2_symLabelNoise_exact_excessRisk
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {κ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞}
    (hG : Task.GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η)
    (h : ZMod p × ZMod p → ZMod q) :
    StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        Limits.SymmetricLabelNoise.zeroOnePointLoss h =
      η.toReal * ((q : ℝ) - 1) / (q : ℝ) +
        (1 - η.toReal) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
    StatLean.StatisticalLearning.bestRisk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        {g : ZMod p × ZMod p → ZMod q | Measurable g}
        Limits.SymmetricLabelNoise.zeroOnePointLoss =
      η.toReal * ((q : ℝ) - 1) / (q : ℝ) ∧
    StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        Limits.SymmetricLabelNoise.zeroOnePointLoss h -
      StatLean.StatisticalLearning.bestRisk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
        {g : ZMod p × ZMod p → ZMod q | Measurable g}
        Limits.SymmetricLabelNoise.zeroOnePointLoss =
      (1 - η.toReal) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) := by
  have hcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by rw [ZMod.card]
  have hr := Limits.SymmetricLabelNoise.symLabelNoise_zeroOne_risk_eq hG h
  have hb := Limits.SymmetricLabelNoise.symLabelNoise_bayesRisk_eq hG
  have hdf : Limits.SymmetricLabelNoise.disagreeFrac h (relabelFoldedTarget π_in π_out) =
      foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) :=
    (foldedDisagreeFrac_eq_disagreeFrac h (relabelFoldedTarget π_in π_out)).symm
  rw [hcard, hdf] at hr
  rw [hcard] at hb
  refine ⟨hr, hb, ?_⟩
  rw [hr, hb]; ring

/-- **Task 2 ERM PAC bound under `Task.GuardedSymmetricLabelNoise` (`η < 1`):**
directly instantiates `Theorems.Generalization.SymmetricLabelNoise.symLabelNoise_minEmpErr_pac_bound`. -/
theorem task2_symLabelNoise_erm_pac_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {κ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞}
    (hG : Task.GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η) (hη : η < 1)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q)
    (herm_min : ∀ d, ∀ h ∈ foldedHypothesisClass p q,
      StatLean.StatisticalLearning.empRisk Limits.SymmetricLabelNoise.zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk Limits.SymmetricLabelNoise.zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ) n
        {d | ε < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) *
          Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)) := by
  have hevent :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ε < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} =
        {d | ε < Limits.SymmetricLabelNoise.disagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} := by
    ext d; simp [foldedDisagreeFrac_eq_disagreeFrac]; rfl
  rw [hevent, ← card_foldedHypothesisFinset_prime hp hq hqp]
  exact Generalization.SymmetricLabelNoise.symLabelNoise_minEmpErr_pac_bound hG hη
    (foldedHypothesisFinset p q)
    ((mem_foldedHypothesisFinset _).mpr ⟨(π_in, π_out), rfl⟩) hn hε erm
    (fun d => (mem_foldedHypothesisFinset _).mpr (herm_mem d))
    (fun d h hh => herm_min d h ((mem_foldedHypothesisFinset h).mp hh))

/-- **Task 2 KL Le Cam `Ω(η * p² / (q² * (1 - η)²))` minimax lower bound under
`Task.GuardedSymmetricLabelNoise`:** directly instantiates
`Theorems.Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_lower_bound` along the sharp
shift-`q` transposition. -/
theorem task2_symLabelNoise_leCam_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {κ₁ κ₂ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞}
    (hG₁ : Task.GuardedSymmetricLabelNoise κ₁ (relabelFoldedTarget π_in π_out) η)
    (hG₂ : Task.GuardedSymmetricLabelNoise κ₂
      (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) η)
    (hη_pos : 0 < η) {n : ℕ}
    (hn_small : (n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - η.toReal) ^ 2) ≤
      η.toReal * ((p : ℝ) * (p : ℝ)))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      max (StatLean.StatisticalLearning.sampleLaw
            ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁) n
            {d | A d ≠ relabelFoldedTarget π_in π_out})
          (StatLean.StatisticalLearning.sampleLaw
            ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂) n
            {d | A d ≠ relabelFoldedTarget
              (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}) ∧
    ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂) n) ∧
    ENNReal.ofReal ((1 - η.toReal) * (q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (relabelFoldedTarget π_in π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₁) n)
          (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂)
                Limits.SymmetricLabelNoise.zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂)
                Limits.SymmetricLabelNoise.zeroOnePointLoss
                (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ₂) n) := by
  let π₂ : Equiv.Perm (ZMod p) := Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  have h1η_nn : 0 ≤ 1 - η.toReal := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rw [ENNReal.toReal_one] at h; linarith
  have huv : π_in 0 ≠ π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (π_in.injective h)
  have hne : relabelFoldedTarget π_in π_out ≠ relabelFoldedTarget π₂ π_out :=
    (inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 π_in π_out huv).symm
  have hdis_le :
      Limits.SymmetricLabelNoise.disagreeFrac
        (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) ≤
      4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
    change disagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) ≤ _
    rw [← foldedDisagreeFrac_eq_disagreeFrac, foldedDisagreeFrac_symm]
    exact foldedDisagreeFrac_inputSwap_zero_q_le hp hq hqp π_in π_out
  have hdis_ge : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      Limits.SymmetricLabelNoise.disagreeFrac
        (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
    change _ ≤ disagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out)
    rw [← foldedDisagreeFrac_eq_disagreeFrac, foldedDisagreeFrac_symm]
    exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
  have hkl_small : (n : ℝ) * ((Fintype.card (ZMod q) : ℝ) / η.toReal) *
      (1 - η.toReal) ^ 2 *
      Limits.SymmetricLabelNoise.disagreeFrac
        (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) ≤ 1 / 2 := by
    rw [ZMod.card]
    calc (n : ℝ) * ((q : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 *
            Limits.SymmetricLabelNoise.disagreeFrac
              (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out)
        ≤ (n : ℝ) * ((q : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 *
            (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hdis_le (by positivity)
      _ = ((n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - η.toReal) ^ 2)) /
            (2 * (η.toReal * ((p : ℝ) * (p : ℝ)))) := by
          field_simp [hp_pos.ne', hηR_pos.ne']; ring
      _ ≤ (η.toReal * ((p : ℝ) * (p : ℝ))) / (2 * (η.toReal * ((p : ℝ) * (p : ℝ)))) :=
          div_le_div_of_nonneg_right hn_small (by positivity)
      _ = 1 / 2 := by field_simp [hp_pos.ne', hηR_pos.ne']
  have hlc := Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_lower_bound
    hG₁ hG₂ hη_pos hne hkl_small A
  refine ⟨hlc.1, ?_, ?_⟩
  · have h2 : ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
        ENNReal.ofReal (Limits.SymmetricLabelNoise.disagreeFrac
          (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) / 4) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (q : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
          (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right hdis_ge (by norm_num)
    have hcongr : ∀ f g : ZMod p × ZMod p → ZMod q,
        foldedDisagreeFrac f g = Limits.SymmetricLabelNoise.disagreeFrac f g := fun f g =>
      foldedDisagreeFrac_eq_disagreeFrac f g
    simpa only [hcongr] using h2.trans hlc.2.1
  · refine (ENNReal.ofReal_le_ofReal ?_).trans hlc.2.2
    have h1 : (1 - η.toReal) * (q : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
        (1 - η.toReal) * (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdis_ge h1η_nn) (by norm_num)

end SymmetricLabelNoiseInstances

/-! ## Section 4: `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` over `FoldedModAdd` -/

section FamiliesAndDominance

variable {p q : ℕ} [NeZero p] [NeZero q]
variable (O Θ U : Type*) [MeasurableSpace U]

/-! ### 4A: Sharp `4q / p²` vs. Loose `4 / p` Huber Contamination Breakdown (`Dominates` & `StrictlyDominates`) -/

/-- Query parameter for Huber contamination breakdown on Task 2 (`FoldedModAdd`). -/
structure FoldedBreakdownQuery (p q : ℕ) [NeZero p] [NeZero q] where
  π_in : Equiv.Perm (ZMod p)
  π_out : Equiv.Perm (ZMod q)
  ε : ℝ≥0∞

/-- Shared breakdown impossibility conclusion: there exists a relabelled neighbor `π₂` and
guarded contaminated laws `(Q₁, S₁)`, `(Q₂, S₂)` with `tvDist S₁ S₂ = 0` forcing every estimator
to suffer exact-recovery error `≥ 1 / 2` and expected `0-1` risk `≥ q / p²`. -/
def foldedBreakdownConclusion (n : ℕ) (I : FoldedBreakdownQuery p q) : Prop :=
  ∃ (π₂ : Equiv.Perm (ZMod p))
    (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
    (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
    Sampling.GuardedContaminated (foldedIidExampleLaw p q I.π_in I.π_out) Q₁ I.ε S₁ ∧
    Sampling.GuardedContaminated (foldedIidExampleLaw p q π₂ I.π_out) Q₂ I.ε S₂ ∧
    Probability.tvDist S₁ S₂ = 0 ∧
    (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
      ENNReal.ofReal (1 / 2) ≤
        max (S₁ {d | A d ≠ relabelFoldedTarget I.π_in I.π_out})
            (S₂ {d | A d ≠ relabelFoldedTarget π₂ I.π_out})) ∧
    (∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
      ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
        max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget I.π_in I.π_out)) ∂S₁)
            (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget π₂ I.π_out)) ∂S₂))

/-- Loose `ε ≥ 4 / p` Huber contamination breakdown `TheoremFamily` (from `FoldedModAdd`). -/
def foldedLooseContaminationBreakdown_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) (n : ℕ) :
    TheoremFamily (FoldedBreakdownQuery p q) where
  region := {I | ENNReal.ofReal (4 / (p : ℝ)) ≤ I.ε ∧ I.ε ≤ 1}
  conclusion := foldedBreakdownConclusion n
  family := .limits
  signature :=
    { observable := .perturbationRobustness
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := by
    rintro I ⟨hlo, hhi⟩
    obtain ⟨Q₁, Q₂, S₁, S₂, h1, h2, htv, herr, hrisk⟩ :=
      folded_contaminated_breakdown_leCam_lower_bound hp hq hqp hp5 I.π_in I.π_out n hlo hhi
    exact ⟨Equiv.swap (0 : ZMod p) 1 * I.π_in, Q₁, Q₂, S₁, S₂, h1, h2, htv, herr, hrisk⟩

/-- Sharp `ε ≥ 4 * q / p²` Huber contamination breakdown `TheoremFamily` (from `Task2TightAndNoise`). -/
def foldedSharpContaminationBreakdown_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) (n : ℕ) :
    TheoremFamily (FoldedBreakdownQuery p q) where
  region := {I | ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ I.ε ∧ I.ε ≤ 1}
  conclusion := foldedBreakdownConclusion n
  family := .limits
  signature :=
    { observable := .perturbationRobustness
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := by
    rintro I ⟨hlo, hhi⟩
    obtain ⟨Q₁, Q₂, S₁, S₂, h1, h2, htv, herr, hrisk⟩ :=
      folded_contaminated_sharp_breakdown_leCam_lower_bound hp hq hqp hp5 I.π_in I.π_out n hlo hhi
    exact ⟨Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in,
      Q₁, Q₂, S₁, S₂, h1, h2, htv, herr, hrisk⟩

/-- **Kernel-checked dominance (`4q / p² ⪰ 4 / p` over `FoldedModAdd`):** the sharp shift-`q`
Huber contamination breakdown strictly widens the provable impossibility region of `FoldedModAdd`
by a factor `p / q`. -/
theorem foldedSharpContaminationBreakdown_dominates_loose
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) (n : ℕ) :
    Dominates
      (foldedSharpContaminationBreakdown_theoremFamily hp hq hqp hp5 n).toClaimSpec
      (foldedLooseContaminationBreakdown_theoremFamily hp hq hqp hp5 n).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro I ⟨hlo, hhi⟩
  refine ⟨?_, hhi⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hqpR : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
  have hle : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 4 / (p : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hp_pos hp_pos) hp_pos]
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hle).trans hlo

/-- **Kernel-checked strict dominance (`4q / p² ≻ 4 / p` over `FoldedModAdd`):** witnessed at
`ε = 4 * q / p² < 4 / p`. -/
theorem foldedSharpContaminationBreakdown_strictlyDominates_loose
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) (n : ℕ) :
    StrictlyDominates
      (foldedSharpContaminationBreakdown_theoremFamily hp hq hqp hp5 n).toClaimSpec
      (foldedLooseContaminationBreakdown_theoremFamily hp hq hqp hp5 n).toClaimSpec := by
  refine ⟨foldedSharpContaminationBreakdown_dominates_loose hp hq hqp hp5 n, ?_⟩
  intro hrev
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hqpR : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
  let I : FoldedBreakdownQuery p q :=
    ⟨1, 1, ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)))⟩
  have hle1 : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos hp_pos hp_pos)]
    have h8 : 8 * (q : ℝ) ≤ (p : ℝ) * (p : ℝ) := by
      exact_mod_cast eight_mul_q_le_sq hp hq hqp hp5
    linarith
  have hmem_sharp : I ∈ (foldedSharpContaminationBreakdown_theoremFamily hp hq hqp hp5 n).region :=
    ⟨le_rfl, ENNReal.ofReal_le_one.mpr hle1⟩
  have hmem_loose := hrev.1 hmem_sharp
  have hlt : 4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) < 4 / (p : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hp_pos hp_pos) hp_pos]
    nlinarith
  have hltE : I.ε < ENNReal.ofReal (4 / (p : ℝ)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
  exact (not_le_of_gt hltE) hmem_loose.1

private theorem task_deterministic_unique {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {κ : Kernel X Y} {f g : X → Y}
    (hf : Task.Deterministic κ f) (hg : Task.Deterministic κ g) : f = g := by
  funext x
  have hdir : Measure.dirac (f x) = Measure.dirac (g x) := (hf x).symm.trans (hg x)
  have h1 := congrArg (fun μ : Measure Y => μ {f x}) hdir
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h1
  by_contra hne
  simp [Ne.symm hne] at h1

/-- Expected `0-1` risk upper-bound `TheoremFamily` on `FoldedModAdd.foldedContaminatedRegion`
matching `foldedSharpContaminationBreakdown_theoremFamily` at `ε ≤ q / (6 * p²)`. -/
def foldedContaminatedExpectedRiskUpper_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (n : ℕ)
    {ε : ℝ≥0∞} (hε : ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * ((p : ℝ) * (p : ℝ)))))
    (hsample : (18 * ((p : ℝ) * (p : ℝ)) / (q : ℝ)) *
      Real.log (4 * ((p : ℝ) * (p : ℝ)) *
        (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ)) ≤ (n : ℝ)) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedContaminatedRegion p q O Θ U n ε
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      ∀ erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
        (∀ d, erm d ∈ foldedHypothesisClass p q) →
        (∀ d, foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d fstar) →
        ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) fstar) ∂s.sampling <
          ENNReal.ofReal ((q : ℝ) / ((p : ℝ) * (p : ℝ)))
  family := .robustness
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .expectation
      modality := .upper }
  proved := by
    rintro s ⟨hP, ⟨π_in, π_out, htask⟩, Q, hG⟩ fstar hf erm herm_mem herm_min
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      task_deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hdata : s.world.dataLaw = foldedIidExampleLaw p q π_in π_out := by
      unfold World.dataLaw foldedIidExampleLaw
      rw [hP, htask]
    have hG' : Sampling.GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε s.sampling :=
      hdata ▸ hG
    rw [hfeq] at herm_min ⊢
    exact (folded_contaminated_expected_risk_upper_q_div_psq hp hq hqp π_in π_out
      hG' hε hsample erm herm_mem herm_min).2.2

/-! ### 4B: Sharp `Ω((p² / q) log (p / q))` vs. Loose `Ω(p log p)` IID Lower Bound (`Dominates` & `StrictlyDominates` over `FoldedModAdd`) -/

omit [NeZero p] [NeZero q] in
private theorem loose_pLogP_le_sharp_psqDivQ_log (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h64 : 64 * q * q ≤ p) :
    (p : ℝ) / 8 * Real.log (p : ℝ) + 1 ≤
      ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) * Real.log ((p : ℝ) / (8 * (q : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have h64R : 64 * (q : ℝ) * (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast h64
  have hdiv_ge8 : (8 : ℝ) ≤ (p : ℝ) / (8 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((p : ℝ) / (8 * (q : ℝ))) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (p : ℝ) / (8 * (q : ℝ)))
    rwa [Real.log_exp] at h
  have hp_le_sq : (p : ℝ) ≤ ((p : ℝ) / (8 * (q : ℝ))) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hlog_p_le : Real.log (p : ℝ) ≤ 2 * Real.log ((p : ℝ) / (8 * (q : ℝ))) := by
    have h := Real.log_le_log hp_pos hp_le_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hterm1 : (p : ℝ) / 8 * Real.log (p : ℝ) ≤
      (p : ℝ) / 4 * Real.log ((p : ℝ) / (8 * (q : ℝ))) := by
    nlinarith
  have hcoeff : (p : ℝ) / 4 + 1 ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h16q : 16 * (q : ℝ) ≤ (p : ℝ) := by nlinarith
    have h4q1 : 4 * (q : ℝ) + 1 ≤ (p : ℝ) := by nlinarith
    nlinarith
  nlinarith

/-- Sharp `Ω((p² / q) log (p / q))` multi-swap IID lower-bound `TheoremFamily` grounded on
`Assumptions.Instances.ModArith.foldedIIDRegion`. -/
def foldedIIDMultiSwapLower_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p) {n : ℕ}
    (hn_small : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) *
      Real.log ((p : ℝ) / (8 * (q : ℝ)))) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n) where
  region := foldedIIDRegion p q O Θ U n
  conclusion := fun s =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic s.world.task fstar →
      ENNReal.ofReal (1 / 2) ≤
        s.sampling {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ fstar ∧
            ∀ i, h (d i).1 = (d i).2}
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .lower }
  proved := by
    rintro s ⟨hP, π_in, π_out, htask, hIID⟩ fstar hf
    have hfeq : fstar = relabelFoldedTarget π_in π_out :=
      task_deterministic_unique (htask ▸ hf) (relabelFoldedTask_deterministic π_in π_out)
    have hS : s.sampling = foldedIidDatasetLaw p q π_in π_out n := by
      rw [hIID]
      unfold World.dataLaw foldedIidDatasetLaw foldedIidExampleLaw
      rw [hP, htask]
    rw [hfeq, hS]
    exact folded_iid_multiSwap_log_lower_bound hp hq h16 π_in π_out hn_small

/-- **Kernel-checked dominance over `FoldedModAdd.foldedIIDMissingSymbolLower_theoremFamily`:**
for fixed `n` in the `Ω(p log p)` range (`64 * q² ≤ p`), the sharp multi-swap `TheoremFamily`
directly dominates `FoldedModAdd`'s missing-symbol `TheoremFamily` on `BatchSetup`. -/
theorem foldedIIDMultiSwapLower_dominates_missingSymbol
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h64 : 64 * q * q ≤ p) {n : ℕ}
    (hn_loose : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ)) :
    Dominates
      (foldedIIDMultiSwapLower_theoremFamily O Θ U hp hq (by have := hq.two_le; nlinarith)
        (hn_loose.trans (by linarith [loose_pLogP_le_sharp_psqDivQ_log hp hq h64]))).toClaimSpec
      (foldedIIDMissingSymbolLower_theoremFamily O Θ U hp hq
        (by have := hq.two_le; nlinarith) (by have := hq.two_le; nlinarith) hn_loose).toClaimSpec :=
  ⟨Set.Subset.rfl, fun _ _ h => h⟩

/-- Variable-sample-size loose `Ω(p log p)` IID lower-bound `TheoremFamily` on
`Sigma (fun n => BatchSetup ... n)` (budget constraint inside the region, backed by `FoldedModAdd`). -/
def foldedIIDMissingSymbolLowerBudget_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p) :
    TheoremFamily (Sigma (fun n : ℕ => BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n)) where
  region := {ns | (ns.1 : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ) ∧
    ns.2 ∈ foldedIIDRegion p q O Θ U ns.1}
  conclusion := fun ns =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic ns.2.world.task fstar →
      ENNReal.ofReal (1 / 2) ≤
        ns.2.sampling {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ fstar ∧
            ∀ i, h (d i).1 = (d i).2}
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .lower }
  proved := fun ns ⟨hn_small, hs⟩ =>
    (foldedIIDMissingSymbolLower_theoremFamily O Θ U hp hq hqp hp17 hn_small).proved ns.2 hs

/-- Variable-sample-size sharp `Ω((p² / q) log (p / q))` multi-swap IID lower-bound `TheoremFamily`
on `Sigma (fun n => BatchSetup ... n)`. -/
def foldedIIDMultiSwapLowerBudget_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p) :
    TheoremFamily (Sigma (fun n : ℕ => BatchSetup (ZMod p × ZMod p) (ZMod q) O Θ U n)) where
  region := {ns | (ns.1 : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) *
      Real.log ((p : ℝ) / (8 * (q : ℝ))) ∧
    ns.2 ∈ foldedIIDRegion p q O Θ U ns.1}
  conclusion := fun ns =>
    ∀ fstar : ZMod p × ZMod p → ZMod q, Task.Deterministic ns.2.world.task fstar →
      ENNReal.ofReal (1 / 2) ≤
        ns.2.sampling {d | ∃ h ∈ foldedHypothesisClass p q, h ≠ fstar ∧
            ∀ i, h (d i).1 = (d i).2}
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .highProb
      modality := .lower }
  proved := fun ns ⟨hn_small, hs⟩ =>
    (foldedIIDMultiSwapLower_theoremFamily O Θ U hp hq h16 hn_small).proved ns.2 hs

/-- **Kernel-checked dominance (`Ω((p² / q) log (p / q)) ⪰ Ω(p log p)` over `FoldedModAdd`):**
whenever `64 * q² ≤ p`, the sharp multi-swap budget `TheoremFamily` dominates `FoldedModAdd`'s
missing-symbol budget `TheoremFamily`. -/
theorem foldedIIDMultiSwapLowerBudget_dominates_missingSymbol
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h64 : 64 * q * q ≤ p) :
    Dominates
      (foldedIIDMultiSwapLowerBudget_theoremFamily O Θ U hp hq
        (by have := hq.two_le; nlinarith)).toClaimSpec
      (foldedIIDMissingSymbolLowerBudget_theoremFamily O Θ U hp hq
        (by have := hq.two_le; nlinarith) (by have := hq.two_le; nlinarith)).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro ⟨n, s⟩ ⟨hn, hs⟩
  exact ⟨hn.trans (by linarith [loose_pLogP_le_sharp_psqDivQ_log hp hq h64]), hs⟩

/-- **Kernel-checked strict dominance (`Ω((p² / q) log (p / q)) ≻ Ω(p log p)` over `FoldedModAdd`):**
witnessed constructively by `foldedIIDWitnessSetup` at `n = ⌊(p / 8) * log p⌋ + 1`. -/
theorem foldedIIDMultiSwapLowerBudget_strictlyDominates_missingSymbol
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h64 : 64 * q * q ≤ p) :
    StrictlyDominates
      (foldedIIDMultiSwapLowerBudget_theoremFamily (ZMod q) (ZMod p × ZMod p → ZMod q)
        (ZMod p × ZMod p → ZMod q) hp hq (by have := hq.two_le; nlinarith)).toClaimSpec
      (foldedIIDMissingSymbolLowerBudget_theoremFamily (ZMod q) (ZMod p × ZMod p → ZMod q)
        (ZMod p × ZMod p → ZMod q) hp hq (by have := hq.two_le; nlinarith)
        (by have := hq.two_le; nlinarith)).toClaimSpec := by
  refine ⟨foldedIIDMultiSwapLowerBudget_dominates_missingSymbol _ _ _ hp hq h64, ?_⟩
  intro hrev
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  let L : ℝ := (p : ℝ) / 8 * Real.log (p : ℝ)
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  let n : ℕ := Nat.floor L + 1
  have hn_gt : L < (n : ℝ) := by
    dsimp only [n]; push_cast; exact Nat.lt_floor_add_one L
  have hn_le : (n : ℝ) ≤ L + 1 := by
    dsimp only [n]; push_cast
    linarith [Nat.floor_le hL_nn]
  have hn_sharp : (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (16 * (q : ℝ)) *
      Real.log ((p : ℝ) / (8 * (q : ℝ))) :=
    hn_le.trans (loose_pLogP_le_sharp_psqDivQ_log hp hq h64)
  let s := foldedIIDWitnessSetup p q 1 1 n
  have hs : s ∈ foldedIIDRegion p q (ZMod q) (ZMod p × ZMod p → ZMod q)
      (ZMod p × ZMod p → ZMod q) n :=
    ⟨rfl, 1, 1, rfl, rfl⟩
  have hmem_sharp : (⟨n, s⟩ : Sigma (fun k : ℕ =>
      BatchSetup (ZMod p × ZMod p) (ZMod q) (ZMod q)
        (ZMod p × ZMod p → ZMod q) (ZMod p × ZMod p → ZMod q) k)) ∈
      (foldedIIDMultiSwapLowerBudget_theoremFamily (ZMod q) (ZMod p × ZMod p → ZMod q)
        (ZMod p × ZMod p → ZMod q) hp hq (by have := hq.two_le; nlinarith)).region :=
    ⟨hn_sharp, hs⟩
  have hmem_loose := hrev.1 hmem_sharp
  exact (not_le_of_gt hn_gt) hmem_loose.1

/-! ### 4C: `DominatesVia` Lifts from General `Theorems.{Generalization,Limits}.SymmetricLabelNoise` to Task 1 & Task 2 -/

/-- Task-2 symmetric-label-noise ERM query instance. -/
structure Task2SymNoiseERMQuery (p q : ℕ) [NeZero p] [NeZero q] (n : ℕ) where
  π_in : Equiv.Perm (ZMod p)
  π_out : Equiv.Perm (ZMod q)
  κ : Kernel (ZMod p × ZMod p) (ZMod q)
  η : ℝ≥0∞
  ε : ℝ
  erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)

/-- `TheoremFamily`: Task 2 ERM PAC bound under `Task.GuardedSymmetricLabelNoise`. -/
def task2SymNoiseERM_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) {n : ℕ} (hn : 1 ≤ n) :
    TheoremFamily (Task2SymNoiseERMQuery p q n) where
  region := {I | Task.GuardedSymmetricLabelNoise I.κ (relabelFoldedTarget I.π_in I.π_out) I.η ∧
    I.η < 1 ∧ 0 < I.ε ∧
    (∀ d, I.erm d ∈ foldedHypothesisClass p q) ∧
    (∀ d, ∀ h ∈ foldedHypothesisClass p q,
      StatLean.StatisticalLearning.empRisk Limits.SymmetricLabelNoise.zeroOnePointLoss d (I.erm d) ≤
        StatLean.StatisticalLearning.empRisk Limits.SymmetricLabelNoise.zeroOnePointLoss d h)}
  conclusion := fun I =>
    StatLean.StatisticalLearning.sampleLaw
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ I.κ) n
        {d | I.ε < foldedDisagreeFrac (I.erm d) (relabelFoldedTarget I.π_in I.π_out)} ≤
      ENNReal.ofReal
        (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) *
          Real.exp (-(n : ℝ) * (1 - I.η.toReal) ^ 2 * I.ε ^ 2 / 2))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun I ⟨hG, hη, hε, hmem, hmin⟩ =>
    task2_symLabelNoise_erm_pac_bound hp hq hqp I.π_in I.π_out hG hη hn hε I.erm hmem hmin

/-- **Kernel-checked pullback dominance (`DominatesVia`):** the task-agnostic
`Theorems.Generalization.SymmetricLabelNoise.symLabelNoise_erm_pac_family` dominates Task 2's
`task2SymNoiseERM_theoremFamily`. -/
theorem symLabelNoiseERM_dominatesVia_task2
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) {n : ℕ} (hn : 1 ≤ n) :
    DominatesVia
      (fun I : Task2SymNoiseERMQuery p q n =>
        ({ κ := I.κ
           fstar := relabelFoldedTarget I.π_in I.π_out
           η := I.η
           H := foldedHypothesisFinset p q
           ε := I.ε
           erm := I.erm } :
          Generalization.SymmetricLabelNoise.SymNoiseERMInstance (ZMod p × ZMod p) (ZMod q) n))
      (Generalization.SymmetricLabelNoise.symLabelNoise_erm_pac_family
        (ZMod p × ZMod p) (ZMod q) hn).toClaimSpec
      (task2SymNoiseERM_theoremFamily hp hq hqp hn).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨hG, hη, hε, hmem, hmin⟩
    exact ⟨hG, hη, (mem_foldedHypothesisFinset _).mpr ⟨(I.π_in, I.π_out), rfl⟩, hε,
      fun d => (mem_foldedHypothesisFinset _).mpr (hmem d),
      fun d h hh => hmin d h ((mem_foldedHypothesisFinset h).mp hh)⟩
  · rintro I _ hpac
    dsimp only [Generalization.SymmetricLabelNoise.symLabelNoise_erm_pac_family,
      task2SymNoiseERM_theoremFamily] at hpac ⊢
    rw [card_foldedHypothesisFinset_prime hp hq hqp] at hpac
    have hevent :
        {d : Fin n → (ZMod p × ZMod p) × ZMod q |
            I.ε < foldedDisagreeFrac (I.erm d) (relabelFoldedTarget I.π_in I.π_out)} =
          {d | I.ε < Limits.SymmetricLabelNoise.disagreeFrac (I.erm d)
            (relabelFoldedTarget I.π_in I.π_out)} := by
      ext d; simp [foldedDisagreeFrac_eq_disagreeFrac]; rfl
    rwa [hevent]

/-- Task-2 symmetric-label-noise two-point Le Cam query instance. -/
structure Task2SymNoiseLeCamQuery (p q : ℕ) [NeZero p] [NeZero q] where
  π_in : Equiv.Perm (ZMod p)
  π_out : Equiv.Perm (ZMod q)
  κ₁ : Kernel (ZMod p × ZMod p) (ZMod q)
  κ₂ : Kernel (ZMod p × ZMod p) (ZMod q)
  η : ℝ≥0∞

/-- `TheoremFamily`: Task 2 KL Le Cam `Ω(η * p² / (q² * (1 - η)²))` minimax lower bound under
`Task.GuardedSymmetricLabelNoise`. -/
def task2SymNoiseLeCam_theoremFamily
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) (n : ℕ) :
    TheoremFamily (Task2SymNoiseLeCamQuery p q) where
  region := {I | Task.GuardedSymmetricLabelNoise I.κ₁ (relabelFoldedTarget I.π_in I.π_out) I.η ∧
    Task.GuardedSymmetricLabelNoise I.κ₂
      (relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out) I.η ∧
    0 < I.η ∧
    (n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - I.η.toReal) ^ 2) ≤ I.η.toReal * ((p : ℝ) * (p : ℝ))}
  conclusion := fun I => ∀ A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q),
    ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget I.π_in I.π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ I.κ₁) n)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ I.κ₂) n)
  family := .limits
  signature :=
    { observable := .sampleOrQueryComplexity
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := fun I ⟨hG₁, hG₂, hη, hsmall⟩ A =>
    (task2_symLabelNoise_leCam_lower_bound hp hq hqp hp5 I.π_in I.π_out hG₁ hG₂ hη hsmall A).2.1

/-- **Kernel-checked pullback dominance (`DominatesVia`):** the task-agnostic
`Theorems.Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_family` dominates Task 2's
`task2SymNoiseLeCam_theoremFamily`. -/
theorem symLabelNoiseLeCam_dominatesVia_task2
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) (n : ℕ) :
    DominatesVia
      (fun I : Task2SymNoiseLeCamQuery p q =>
        ({ κ₁ := I.κ₁
           κ₂ := I.κ₂
           f₁ := relabelFoldedTarget I.π_in I.π_out
           f₂ := relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out
           η := I.η } :
          Limits.SymmetricLabelNoise.SymNoiseTwoPointInstance (ZMod p × ZMod p) (ZMod q) n))
      (Limits.SymmetricLabelNoise.symLabelNoise_leCam_kl_family
        (ZMod p × ZMod p) (ZMod q) n).toClaimSpec
      (task2SymNoiseLeCam_theoremFamily hp hq hqp hp5 n).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨hG₁, hG₂, hη, hsmall⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hη_top : I.η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
    have hηR_pos : 0 < I.η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    have huv : I.π_in 0 ≠ I.π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (I.π_in.injective h)
    have hne : relabelFoldedTarget I.π_in I.π_out ≠
        relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out :=
      (inputSwap_relabelFoldedTarget_ne hp hq hqp hp5 I.π_in I.π_out huv).symm
    have hdis_le :
        Limits.SymmetricLabelNoise.disagreeFrac (relabelFoldedTarget I.π_in I.π_out)
          (relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out) ≤
        4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
      change disagreeFrac _ _ ≤ _
      rw [← foldedDisagreeFrac_eq_disagreeFrac, foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_zero_q_le hp hq hqp I.π_in I.π_out
    refine ⟨hG₁, hG₂, hη, hne, ?_⟩
    rw [ZMod.card]
    calc (n : ℝ) * ((q : ℝ) / I.η.toReal) * (1 - I.η.toReal) ^ 2 *
            Limits.SymmetricLabelNoise.disagreeFrac (relabelFoldedTarget I.π_in I.π_out)
              (relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out)
        ≤ (n : ℝ) * ((q : ℝ) / I.η.toReal) * (1 - I.η.toReal) ^ 2 *
            (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hdis_le (by positivity)
      _ = ((n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - I.η.toReal) ^ 2)) /
            (2 * (I.η.toReal * ((p : ℝ) * (p : ℝ)))) := by
          field_simp [hp_pos.ne', hηR_pos.ne']; ring
      _ ≤ (I.η.toReal * ((p : ℝ) * (p : ℝ))) / (2 * (I.η.toReal * ((p : ℝ) * (p : ℝ)))) :=
          div_le_div_of_nonneg_right hsmall (by positivity)
      _ = 1 / 2 := by field_simp [hp_pos.ne', hηR_pos.ne']
  · rintro I _ hlc A
    have huv : I.π_in 0 ≠ I.π_in (q : ZMod p) := fun h => zero_ne_q_zmod hq hqp (I.π_in.injective h)
    have hdis_ge : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        Limits.SymmetricLabelNoise.disagreeFrac (relabelFoldedTarget I.π_in I.π_out)
          (relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out) := by
      change _ ≤ disagreeFrac _ _
      rw [← foldedDisagreeFrac_eq_disagreeFrac, foldedDisagreeFrac_symm]
      exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 I.π_in I.π_out huv
    have h2 : ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
        ENNReal.ofReal (Limits.SymmetricLabelNoise.disagreeFrac (relabelFoldedTarget I.π_in I.π_out)
          (relabelFoldedTarget (Equiv.swap (I.π_in 0) (I.π_in (q : ZMod p)) * I.π_in) I.π_out) / 4) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (q : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
          (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right hdis_ge (by norm_num)
    have hcongr : ∀ f g : ZMod p × ZMod p → ZMod q,
        foldedDisagreeFrac f g = Limits.SymmetricLabelNoise.disagreeFrac f g := fun f g =>
      foldedDisagreeFrac_eq_disagreeFrac f g
    simpa only [hcongr] using h2.trans (hlc A)

end FamiliesAndDominance

end OpenTheory.Theorems.Instances.ModArith.Task2TightAndNoise
