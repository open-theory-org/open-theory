import Assumptions.Generative.Guarded
import Assumptions.Instances.FoldedModularAddition
import Assumptions.Instances.RelabelledModularAddition
import Foundations.Probability.BinomialTail
import Foundations.Probability.ChernoffWitness
import Foundations.Probability.Pinsker
import Foundations.Probability.TotalVariation
import Theory.Generative.FiniteWithoutReplacement
import Theory.Instances.ModArith.FoldedModAdd
import Theory.Instances.ModArith.RelabelledModAddSampling
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Sharp Task-2 Lower Bounds, Contamination Seal, and Symmetric Label Noise

Closes the Task-2 contamination and sample-complexity lower bounds to their sharp geometric scales
and develops a complete finite-class symmetric label-noise (`GuardedSymmetricLabelNoise`) theory
instantiated to both Task 1 (`RelabelledModularAddition`) and Task 2 (`FoldedModularAddition`):

1. **Section 1 — Sharp `Θ(q / p²)` Huber Contamination Breakdown & Separation vs. Task 1:**
   tightens Task 2's contamination breakdown threshold from `4 / p` to `4 * q / p²` via the
   shift-`q` transposition `swap (π_in 0) (π_in q) * π_in` (`foldedDisagreeCount ≤ 4 * q`),
   proving complete indistinguishability (`tvDist S₁ S₂ = 0`), minimax exact-recovery error
   `≥ 1 / 2` and expected 0-1 risk `≥ q / p²`, a matching same-observable expected-risk upper
   bound (`< q / p²` for `ε ≤ q / (6 p²)`, `folded_contaminated_expected_risk_upper_q_div_psq`)
   paired into the constant-ratio-24 sharp bracket
   `folded_contaminated_sharp_theta_q_div_psq_bracket`, and strict separation from Task 1 whenever
   `144 * q < p` (rates `ε` where Task 1 recovers w.p. `≥ 1 - δ` while Task 2 is impossible).
2. **Section 2 — Sharp `Ω(p² / q)` & `Ω((p² / q) log (p / q))` Lower Bounds & Separation vs. Task 1:**
   proves `Ω(p² / q)` two-point `leCam_two_point_tv` minimax exact-recovery (`≥ 1 / 4`) and 0-1 risk
   (`≥ q / (2 * p²)`) lower bounds under both `Sampling.IID` and `Sampling.WithoutReplacement` for
   `n ≤ p² / (8 * q)`, proves strict sample-complexity separation from Task 1 (`Θ(p log p)`), and
   proves a multi-swap coupon-collector `Ω((p² / q) log (p / q))` lower bound (both version-space
   ambiguity `≥ 1 / 2` and algorithm-independent hypercube minimax error `≥ 1 / 4`) via `⌊p / (4q)⌋`
   disjoint shift-`q` swaps.
3. **Section 3 — General Symmetric Label Noise (`GuardedSymmetricLabelNoise`):**
   exact risk and Bayes-risk identities `risk(h) = η(|Y| - 1)/|Y| + (1 - η) disagreeFrac h f*`,
   excess risk `(1 - η) disagreeFrac h f*`, uniform-convergence ERM PAC bound
   `2 |H| exp (-n (1 - η)² ε² / 2)`, exact 1-sample TV distance `(1 - η) disagreeFrac f₁ f₂`,
   exact 1-sample KL divergence and `n`-sample KL tensorization bound, and Pinsker/KL Le Cam
   `Ω(η / (|Y| (1 - η)² disagreeFrac f₁ f₂))` minimax lower bounds.
4. **Section 4 — Task 1 & Task 2 Instantiations of Symmetric Label Noise:**
   specializes exact excess risk, ERM PAC bounds, and KL Le Cam lower bounds to Task 1
   (`Ω(η / (1 - η)²)`) and Task 2 (`Ω(η p² / (q² (1 - η)²))`). -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset InformationTheory
open scoped Classical ENNReal

namespace OpenTheory.Generative.Task2TightAndNoise

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative
open OpenTheory.Generative.FiniteWithoutReplacement
open OpenTheory.Generative.RelabelledModAddSampling
open OpenTheory.Generative.FoldedModAdd
open OpenTheory.Probability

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
theorem eight_mul_q_le_sq (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) :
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

/-- **Bernoulli's inequality on `[0, 1]`:** `(1 - x) ^ n ≥ 1 - n * x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_mul_le_pow_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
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

/-- **Exact linear lower bound on falling-factorial avoidance:** for `n ≤ N` and `k ≤ N`,
`1 - n * k / N ≤ ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ)`. -/
theorem descFactorial_div_ge_one_sub {N k n : ℕ} (hN : 0 < N) (hk : k ≤ N) (hn : n ≤ N) :
    1 - (n : ℝ) * (k : ℝ) / (N : ℝ) ≤
      ((N - k).descFactorial n : ℝ) / (N.descFactorial n : ℝ) := by
  have hstep : ∀ m j : ℕ, (m + 1).descFactorial (j + 1) =
      m.descFactorial (j + 1) + (j + 1) * m.descFactorial j := by
    intro m j
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    by_cases hjm : j ≤ m
    · have h1 : m - j + (j + 1) = m + 1 := by omega
      calc (m + 1) * m.descFactorial j
          = (m - j + (j + 1)) * m.descFactorial j := by rw [h1]
        _ = (m - j) * m.descFactorial j + (j + 1) * m.descFactorial j := by ring
    · have h0 : m.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  have hden_pos : (0 : ℝ) < (N.descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  induction k with
  | zero =>
    simp [div_self hden_pos.ne']
  | succ j ih =>
    have hj : j ≤ N := Nat.le_of_succ_le hk
    have ih' := ih hj
    cases n with
    | zero =>
      simp
    | succ r =>
      have hNm : N - j = (N - (j + 1)) + 1 := by omega
      have hN1 : N = (N - 1) + 1 := by omega
      have hdiff_nat : (N - j).descFactorial (r + 1) =
          (N - (j + 1)).descFactorial (r + 1) + (r + 1) * (N - (j + 1)).descFactorial r := by
        rw [hNm]; exact hstep (N - (j + 1)) r
      have hNdesc_eq : N.descFactorial (r + 1) = N * (N - 1).descFactorial r := by
        conv_lhs => rw [hN1]
        rw [Nat.succ_descFactorial_succ, ← hN1]
      have hmono : (N - (j + 1)).descFactorial r ≤ (N - 1).descFactorial r :=
        Nat.descFactorial_le r (by omega)
      have hN1_pos : (0 : ℝ) < ((N - 1).descFactorial r : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      have hfrac_le : ((r + 1 : ℕ) : ℝ) * ((N - (j + 1)).descFactorial r : ℝ) /
          (N.descFactorial (r + 1) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [hNdesc_eq, Nat.cast_mul, div_le_div_iff₀ (mul_pos hNR hN1_pos) hNR]
        have hmonoR : ((N - (j + 1)).descFactorial r : ℝ) ≤ ((N - 1).descFactorial r : ℝ) := by
          exact_mod_cast hmono
        calc ((r + 1 : ℕ) : ℝ) * ((N - (j + 1)).descFactorial r : ℝ) * (N : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ) * ((N - 1).descFactorial r : ℝ) * (N : ℝ) := by gcongr
          _ = ((r + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N - 1).descFactorial r : ℝ)) := by ring
      have hsplit : ((N - j).descFactorial (r + 1) : ℝ) / (N.descFactorial (r + 1) : ℝ) =
          ((N - (j + 1)).descFactorial (r + 1) : ℝ) / (N.descFactorial (r + 1) : ℝ) +
          ((r + 1 : ℕ) : ℝ) * ((N - (j + 1)).descFactorial r : ℝ) /
            (N.descFactorial (r + 1) : ℝ) := by
        rw [hdiff_nat, Nat.cast_add, Nat.cast_mul, add_div]
      have hcast_j : ((r + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (N : ℝ) =
          ((r + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ) + ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by
        push_cast; ring
      rw [hcast_j]
      linarith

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
exact-recovery error `≥ 1 / 2` and worst-case expected 0-1 risk `≥ q / p²`. -/
theorem folded_contaminated_sharp_breakdown_leCam_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ)
    {ε : ℝ≥0∞}
    (hε_lo : ENNReal.ofReal (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε) (hε_hi : ε ≤ 1) :
    ∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
      (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
      GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
      GuardedContaminated (foldedIidExampleLaw p q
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
  have hG₁ : GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out, hQ₁, hε_hi⟩
  have hG₂ : GuardedContaminated (foldedIidExampleLaw p q π₂ π_out) Q₂ ε S₂ :=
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
contaminated law `GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S`, any sample size
`n ≥ (18 p² / q) * log (4 p² * ((p! * q!) / 2))`, and any empirical-risk minimizer `erm` over
`foldedHypothesisClass p q` satisfying `foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d f*`:
1. the expected 0-1 population risk satisfies
   `∫ d, foldedDisagreeFrac (erm d) f* ∂S ≤ (q - 1 / 2) / p² < q / p²`, and
2. in the exact `ℝ≥0∞` Lebesgue-integral observable of
   `folded_contaminated_sharp_breakdown_leCam_lower_bound`,
   `∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) f*) ∂S < ENNReal.ofReal (q / p²)`. -/
theorem folded_contaminated_expected_risk_upper_q_div_psq
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S)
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

/-- **Paired Sharp `Θ(q / p²)` Huber Contamination Breakdown Bracket (exact same expected-risk
observable on both sides, constant ratio `24 = 4 / (1 / 6)` independent of `p, q`):**
for primes `q < p` with `5 ≤ p`:
1. **Upper (`ε ≤ (1 / 6) * (q / p²)`):** there exists a finite sample size `n ≥ 1` such that for
   EVERY Task-2 target `(π_in, π_out)`, EVERY contamination rate `ε ≤ q / (6 p²)`, EVERY guarded
   contaminated law `(Q, S)`, and EVERY empirical-risk minimizer `erm` over `foldedHypothesisClass p q`,
   the expected 0-1 population risk is strictly `< q / p²` (in both `ℝ` Bochner-integral and
   `ℝ≥0∞` Lebesgue-integral form);
2. **Lower (`4 * (q / p²) ≤ ε ≤ 1`):** for EVERY contamination rate `4 q / p² ≤ ε ≤ 1`, EVERY
   sample size `n`, and EVERY estimator `A`, there exist a Task-2 target `(π_in, π_out)` and a
   guarded contaminated law `(Q, S)` forcing the EXACT SAME expected 0-1 population risk observable
   to be `≥ q / p²` (in both `ℝ` Bochner-integral and `ℝ≥0∞` Lebesgue-integral form). -/
theorem folded_contaminated_sharp_theta_q_div_psq_bracket
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p) :
    (∃ n : ℕ, 1 ≤ n ∧
      ∀ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
        {ε : ℝ≥0∞}, ε ≤ ENNReal.ofReal ((q : ℝ) / (6 * ((p : ℝ) * (p : ℝ)))) →
      ∀ (Q : Measure ((ZMod p × ZMod p) × ZMod q))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S →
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
        GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S ∧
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
Task 1):** whenever `144 * q < p`, `4 * q / p² < 1 / (36 * p)` and there exists a contamination
rate `ε` (`0 < ε < 1 / (36 * p)`) such that at EVERY sample size `n ≥ 48 * p * log (6 * p / δ)`:
(1) for Task 1, under EVERY noise law `Q`, min-empirical-error ERM recovers `relabelTarget π_in`
with probability `≥ 1 - δ`; while
(2) for Task 2 at the EXACT SAME contamination rate `ε` and sample size `n`, there exist guarded
adversarial noise laws `Q₁, Q₂` with `tvDist S₁ S₂ = 0` forcing EVERY estimator `A` to incur
minimax exact-recovery error `≥ 1 / 2` and minimax expected 0-1 risk `≥ q / p²`. -/
theorem folded_contaminated_separation_vs_task1
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hsep_pq : 144 * q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : ℕ} (hsample : 48 * (p : ℝ) * Real.log (6 * (p : ℝ) / δ) ≤ (n : ℝ)) :
    ∃ ε ∈ Set.Ioo (0 : ℝ≥0∞) (ENNReal.ofReal (1 / (36 * (p : ℝ)))),
      (∀ (Q : Measure ((ZMod p × ZMod p) × ZMod p))
        (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)),
        GuardedContaminated (iidExampleLaw p π_in) Q ε S →
        S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π_in ∧
          empErrRate d f ≤ empErrRate d (relabelTarget π_in)} ≤ ENNReal.ofReal δ) ∧
      (∃ (Q₁ Q₂ : Measure ((ZMod p × ZMod p) × ZMod q))
        (S₁ S₂ : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)),
        GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q₁ ε S₁ ∧
        GuardedContaminated (foldedIidExampleLaw p q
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

/-- **Matching Expected 0-1 Risk Upper Bound `< q / p²` under Huber Contamination
(`ε ≤ q / (6 * p²)`):**
for primes `q < p` with `5 ≤ p`, any Huber contamination rate `ε ≤ q / (6 * p²)`, and sufficiently
large sample size `n` (via `folded_contaminated_minEmpErr_recovery_bound` at `Δ = q / p²` and
`δ = 1 / (2 * p²)`), EVERY min-empirical-error ERM over `foldedHypothesisClass p q` achieves
expected 0-1 risk strictly `< q / p²`, matching the expected 0-1 risk minimax lower bound
`≥ q / p²` of `folded_contaminated_sharp_breakdown_leCam_lower_bound` verbatim. -/
theorem folded_contaminated_expected_risk_lt_q_div_psq
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) {n : ℕ}
    {Q : Measure ((ZMod p × ZMod p) × ZMod q)} {ε : ℝ≥0∞}
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hG : GuardedContaminated (foldedIidExampleLaw p q π_in π_out) Q ε S)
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
  have : IsProbabilityMeasure S := hG.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq2 : 2 ≤ q := hq.two_le
  let Δ : ℝ := (q : ℝ) / ((p : ℝ) * (p : ℝ))
  let δ : ℝ := 1 / (2 * (p : ℝ) * (p : ℝ))
  have hΔ : 0 < Δ := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    nlinarith
  have hε' : ε ≤ ENNReal.ofReal (Δ / 6) := by
    have heq : Δ / 6 = (q : ℝ) / (6 * (p : ℝ) * (p : ℝ)) := by dsimp only [Δ]; ring
    rwa [heq]
  have hsample' : (18 / Δ) *
      Real.log (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ) ≤ (n : ℝ) := by
    have h1 : 18 / Δ = 18 * ((p : ℝ) * (p : ℝ)) / (q : ℝ) := by
      dsimp only [Δ]; field_simp [hp_pos.ne', hq_pos.ne']
    have h2 : 2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) / δ =
        4 * ((p : ℝ) * (p : ℝ)) * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) := by
      dsimp only [δ]; field_simp [hp_pos.ne']; ring
    rwa [h1, h2]
  have hrec := folded_contaminated_minEmpErr_recovery_bound hp hq hqp π_in π_out hG hΔ hε' hδ0 hδ1
    hsample'
  let B : Set (Fin n → (ZMod p × ZMod p) × ZMod q) :=
    {d | Δ ≤ foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)}
  have hB_sub : B ⊆ {d | ∃ h ∈ foldedHypothesisClass p q,
      Δ ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
      foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} :=
    fun d hd => ⟨erm d, herm_mem d, hd, herm_min d _ ⟨(π_in, π_out), rfl⟩⟩
  have hSB : S B ≤ ENNReal.ofReal δ := (measure_mono hB_sub).trans hrec
  let c : ℝ := ((q : ℝ) - 1) / ((p : ℝ) * (p : ℝ))
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    exact div_nonneg (by linarith) (by positivity)
  have hpt : ∀ d,
      ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ≤
        ENNReal.ofReal c + B.indicator (1 : (Fin n → (ZMod p × ZMod p) × ZMod q) → ℝ≥0∞) d := by
    intro d
    by_cases hd : d ∈ B
    · rw [Set.indicator_of_mem hd, Pi.one_apply]
      calc ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out))
          ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (foldedDisagreeFrac_le_one _ _)
        _ = 1 := ENNReal.ofReal_one
        _ ≤ ENNReal.ofReal c + 1 := le_add_self
    · rw [Set.indicator_of_notMem hd, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlt : foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out) < Δ := not_le.mp hd
      have hcnt_lt_R :
          (foldedDisagreeCount (erm d) (relabelFoldedTarget π_in π_out) : ℝ) < (q : ℝ) := by
        unfold foldedDisagreeFrac at hlt
        dsimp only [Δ] at hlt
        exact (div_lt_div_iff_of_pos_right (mul_pos hp_pos hp_pos)).mp hlt
      have hcnt_lt : foldedDisagreeCount (erm d) (relabelFoldedTarget π_in π_out) < q := by
        exact_mod_cast hcnt_lt_R
      have hcnt_le :
          (foldedDisagreeCount (erm d) (relabelFoldedTarget π_in π_out) : ℝ) ≤ (q : ℝ) - 1 := by
        have hnat : foldedDisagreeCount (erm d) (relabelFoldedTarget π_in π_out) + 1 ≤ q := hcnt_lt
        have hR :
            (foldedDisagreeCount (erm d) (relabelFoldedTarget π_in π_out) : ℝ) + 1 ≤ (q : ℝ) := by
          exact_mod_cast hnat
        linarith
      unfold foldedDisagreeFrac
      exact div_le_div_of_nonneg_right hcnt_le (by positivity)
  have hle_sum :
      ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ∂S ≤
        ENNReal.ofReal (c + δ) := by
    calc ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ∂S
        ≤ ∫⁻ d, (ENNReal.ofReal c + B.indicator 1 d) ∂S := lintegral_mono hpt
      _ = (∫⁻ _, ENNReal.ofReal c ∂S) + ∫⁻ d, B.indicator 1 d ∂S :=
            lintegral_add_left measurable_const _
      _ = ENNReal.ofReal c + S B := by
            rw [lintegral_const, measure_univ, mul_one,
              lintegral_indicator_one (Set.toFinite _).measurableSet]
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal δ := add_le_add le_rfl hSB
      _ = ENNReal.ofReal (c + δ) := (ENNReal.ofReal_add hc_nn hδ0.le).symm
  have hlt_real : c + δ < (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
    dsimp only [c, δ]
    have hdiff : (q : ℝ) / ((p : ℝ) * (p : ℝ)) -
        (((q : ℝ) - 1) / ((p : ℝ) * (p : ℝ)) + 1 / (2 * (p : ℝ) * (p : ℝ))) =
        1 / (2 * (p : ℝ) * (p : ℝ)) := by
      field_simp [hp_pos.ne']
      ring
    have hpos : (0 : ℝ) < 1 / (2 * (p : ℝ) * (p : ℝ)) := by positivity
    linarith
  exact lt_of_le_of_lt hle_sum ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real)

end SharpContamination

/-! ## Section 2: Sharp `Ω(p² / q)` & `Ω((p² / q) log (p / q))` Lower Bounds & Separation vs. Task 1 -/

section SharpSampleLowerBounds

variable {p q : ℕ} [NeZero p] [NeZero q]

/-- **Sharp two-point IID TV upper bound for latent `(0, q)` swap:**
for primes `q < p` with `5 ≤ p`,
`tvDist (foldedIidDatasetLaw p q π_in π_out n) (foldedIidDatasetLaw p q (swap (π_in 0) (π_in q) * π_in) π_out n)`
`≤ 1 - (1 - 4 * q / p²) ^ n`. -/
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
        ← taskDist, taskDist_uniformOn_eq_disagreeFrac, ← foldedDisagreeFrac_eq_disagreeFrac,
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

/-- **Sharp `Ω(p² / q)` IID exact-recovery and 0-1 risk lower bound (`leCam_two_point_tv`):**
for primes `q < p` with `5 ≤ p` and ANY sample size `n ≤ p² / (8 * q)`, EVERY estimator `A`
suffers minimax exact-recovery error `≥ (1 / 2) * (1 - 4 * q / p²) ^ n ≥ 1 / 4` (hence `≥ 1 / 8`)
and minimax expected 0-1 risk `≥ (q / p²) * (1 - 4 * q / p²) ^ n ≥ q / (2 * p²)`. -/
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

/-- **Sharp `Ω(p² / q)` WithoutReplacement exact-recovery and 0-1 risk lower bound
(`leCam_two_point_tv`):** for primes `q < p` with `5 ≤ p` and ANY sample size `n ≤ p² / (8 * q)`,
EVERY estimator `A` suffers minimax exact-recovery error
`≥ (1 / 2) * ((p² - 4 * q).descFactorial n / (p²).descFactorial n) ≥ 1 / 4` (hence `≥ 1 / 8`)
and minimax expected 0-1 risk
`≥ (q / p²) * ((p² - 4 * q).descFactorial n / (p²).descFactorial n) ≥ q / (2 * p²)`. -/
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
    have hlin := descFactorial_div_ge_one_sub (N := p * p) (k := 4 * q) (n := n)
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
Task 1 `Θ(p log p)`):** for primes `q < p` and confidence `δ ∈ (0, 1]` satisfying
`64 * q * log (4 * p / δ) + 1 ≤ p`, there exists a sample size `n` in
`[8 * p * log (4 * p / δ), p² / (8 * q)]` such that:
(1) Task 1 achieves exact recovery with probability `≥ 1 - δ` under `Sampling.IID`; while
(2) Task 2 suffers algorithm-independent minimax exact-recovery error `≥ 1 / 4` (hence `≥ 1 / 8`)
and minimax expected 0-1 risk `≥ q / (2 * p²)` for EVERY estimator `A`! -/
theorem task2_strictly_harder_than_task1_exact_recovery
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hgap : 64 * (q : ℝ) * Real.log (4 * (p : ℝ) / δ) + 1 ≤ (p : ℝ)) :
    ∃ n : ℕ,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ ((p : ℝ) * (p : ℝ)) / (8 * (q : ℝ)) ∧
      iidDatasetLaw p π_in n
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π_in ∧ ∀ i, f (d i).1 = (d i).2} ≤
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

/-- Elementary `foldMod p q (u + v) = 0` when both canonical representatives are multiples of `q`
and their sum does not wrap modulo `p`. -/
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

/-- Pointwise commuting involution permutation on `ZMod p` toggling each disjoint shift-`q` pair
`(2 * k * q, (2 * k + 1) * q)` (`k < M`) according to `σ : Fin M → Bool`. -/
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

/-- The commuting involution permutation on `ZMod p` indexed by `σ : Fin M → Bool`. -/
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
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftLeftTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          exact hki (Fin.ext (by nlinarith))
        have hne2 : shiftLeftTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val = 2 * i.val + 1 := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne3 : shiftRightTok p q k.val ≠ shiftLeftTok p q i.val := by
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val + 1 = 2 * i.val := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne4 : shiftRightTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftRightTok at hv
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
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftLeftTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          exact hki (Fin.ext (by nlinarith))
        have hne2 : shiftLeftTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val = 2 * i.val + 1 := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne3 : shiftRightTok p q k.val ≠ shiftLeftTok p q i.val := by
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftLeftTok shiftRightTok at hv
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [k.isLt]) hMp),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (by nlinarith [i.isLt]) hMp)] at hv
          have hdiv : 2 * k.val + 1 = 2 * i.val := Nat.eq_of_mul_eq_mul_right hq hv
          omega
        have hne4 : shiftRightTok p q k.val ≠ shiftRightTok p q i.val := by
          intro heq
          have hv := congrArg ZMod.val heq
          unfold shiftRightTok at hv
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

/-- Exact geometry of the `k`-th shift-`q` disagreement set `D_k` (`k < M = p / (4 * q)`):
`|D_k| = 4 * q`, pairwise disjoint for `j ≠ k`, and every pair in `D_k` has one coordinate in
`{a_k, b_k}` and the other outside `⋃_j {a_j, b_j}` (so `hypercubePerm σ` preserves `D_k`). -/
private theorem shift_disagree_geometry
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h16 : 16 * q ≤ p) :
    (∀ k : Fin (p / (4 * q)),
      (disagreeSet
        (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
        (foldedModAdd p q)).card = 4 * q) ∧
    (∀ j k : Fin (p / (4 * q)), j ≠ k →
      Disjoint
        (disagreeSet
          (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q j.val) (shiftRightTok p q j.val)) 1)
          (foldedModAdd p q))
        (disagreeSet
          (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
          (foldedModAdd p q))) ∧
    (∀ (k : Fin (p / (4 * q))) (x : ZMod p × ZMod p),
      x ∈ disagreeSet
        (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
        (foldedModAdd p q) →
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
      (foldedModAdd p q)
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
          · simp only [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a,
              Equiv.Perm.one_apply]
            exact (htok_zero k k _ _ (Or.inr rfl) (Or.inr rfl)).trans
              (htok_zero k k _ _ (Or.inl rfl) (Or.inl rfl)).symm
          · simp [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a, hswap_b,
              add_comm]
        · push Not at hyab
          left; left; left
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, rfl, rfl⟩
          have hswy : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) y = y :=
            Equiv.swap_apply_of_ne_of_ne hyab.1 hyab.2
          simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a, hswy,
            a, b] using hne
      · by_cases hxb : x = b
        · subst hxb
          by_cases hyab : y = a ∨ y = b
          · exfalso; apply hne
            rcases hyab with rfl | rfl
            · simp [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a, hswap_b,
                add_comm]
            · simp only [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_b,
                Equiv.Perm.one_apply]
              exact (htok_zero k k _ _ (Or.inl rfl) (Or.inl rfl)).trans
                (htok_zero k k _ _ (Or.inr rfl) (Or.inr rfl)).symm
          · push Not at hyab
            left; left; right
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, rfl, rfl⟩
            have hswy : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) y = y :=
              Equiv.swap_apply_of_ne_of_ne hyab.1 hyab.2
            have hne' : foldMod p q (a + y) ≠ foldMod p q (b + y) := by
              simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_b, hswy] using hne
            exact hne'.symm
        · by_cases hya : y = a
          · subst hya
            left; right
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, rfl, rfl⟩
            have hswx : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) x = x :=
              Equiv.swap_apply_of_ne_of_ne hxa hxb
            simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a, hswx,
              add_comm, a, b] using hne
          · by_cases hyb : y = b
            · subst hyb
              right
              refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, rfl, rfl⟩
              have hswx : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) x = x :=
                Equiv.swap_apply_of_ne_of_ne hxa hxb
              have hne' : foldMod p q (a + x) ≠ foldMod p q (b + x) := by
                simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_b, hswx,
                  add_comm] using hne
              exact hne'.symm
            · exfalso; apply hne
              have hswx : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) x = x :=
                Equiv.swap_apply_of_ne_of_ne hxa hxb
              have hswy : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) y = y :=
                Equiv.swap_apply_of_ne_of_ne hya hyb
              simp [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswx, hswy]
    · rintro (((⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩) | ⟨z, hz, rfl, rfl⟩) | ⟨z, hz, rfl, rfl⟩)
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2
        simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a, hswz, a, b] using hne
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2.symm
        simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_b, hswz, a, b] using hne
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2
        simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_a, hswz,
          add_comm, a, b] using hne
      · have hzab := hW_disj k k z hz
        have hswz : Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzab.1 hzab.2
        have hne := (Finset.mem_filter.mp hz).2.symm
        simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap, hswap_b, hswz,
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
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h4
      exact (hW_disj k k z hz).2 (Prod.mk.inj heq).1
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
/-- Core second-moment avoidance bound for `M = p / (4 * q) ≥ 4` pairwise disjoint sets of size
`4 * q` in `ZMod p × ZMod p`: under `n ≤ (p² / (16 * q)) * log (p / (8 * q))` IID draws, with
probability at least `1 / 2` at least one set `E k` is completely missed. -/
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
ambiguity):** for primes `q < p` with `16 * q ≤ p` (yielding `M = ⌊p / (4 * q)⌋ ≥ 4` pairwise
disjoint shift-`q` swaps with `4 * q`-element disagreement sets) and any sample size
`n ≤ (p² / (16 * q)) * log (p / (8 * q))`, with probability at least `1 / 2` under
`foldedIidDatasetLaw p q π_in π_out n` there exists a strictly distinct hypothesis
`h ∈ foldedHypothesisClass p q` (`h ≠ relabelFoldedTarget π_in π_out`) agreeing 100% with the
observed training sample. -/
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
  have hqp : q < p := by have := hq.pos; omega
  have hp5 : 5 ≤ p := by have := hq.two_le; omega
  let M : ℕ := p / (4 * q)
  obtain ⟨hD_card, hD_disj, _⟩ := shift_disagree_geometry hp hq h16
  let D : Fin M → Finset (ZMod p × ZMod p) := fun k =>
    disagreeSet
      (relabelFoldedTarget (Equiv.swap (shiftLeftTok p q k.val) (shiftRightTok p q k.val)) 1)
      (foldedModAdd p q)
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
          π_out (foldedModAdd p q (x, y)) := by simp [relabelFoldedTarget]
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
          π_out (foldedModAdd p q (π_in.symm a, π_in.symm b)) := rfl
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
error `≥ 1 / 4` and worst-case expected 0-1 risk `≥ q / p²` over `Equiv.Perm (ZMod p)`. -/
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
      (foldedModAdd p q)
  let τ : (Fin M → Bool) → Equiv.Perm (ZMod p) := hypercubePerm p q M hqpos h2M
  -- Key hypercube invariance: flipping bit `k` changes `relabelFoldedTarget (τ σ) π_out` on EXACTLY `D k`.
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
          foldedModAdd p q z := fun z => by simp [D, disagreeSet]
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
              simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap,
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
              simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap,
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
              simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap,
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
              simpa [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_swap,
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
  -- Dataset law invariance under flipping a missed bit `k`.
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
  -- Probability that a dataset misses at least one `D k` is `≥ 1 / 2` for every `σ`.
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
  -- Direct hypercube averaging over `σ : Fin M → Bool` for any loss `L f π_in`.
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

/-! ## Section 3: General Symmetric Label Noise Theory (`GuardedSymmetricLabelNoise`) -/

section SymmetricLabelNoiseGeneral

/-- Pointwise `0-1` loss for any predictor `h : X → Y` on labelled example `z : X × Y`. -/
def zeroOnePointLoss {X Y : Type*} (h : X → Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 then 0 else 1

/-- Canonical symmetric label-noise kernel on finite spaces: emits `f x` with probability `1 - η`
and a uniform label in `Y` with probability `η`. -/
def symLabelNoiseKernel {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : X → Y) (η : ℝ≥0∞) : Kernel X Y where
  toFun x := (1 - η) • Measure.dirac (f x) + η • uniformOn (Set.univ : Set Y)
  measurable' := measurable_of_countable _

theorem symLabelNoiseKernel_guarded {X Y : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : X → Y) {η : ℝ≥0∞} (hη : η ≤ 1) :
    GuardedSymmetricLabelNoise (symLabelNoiseKernel f η) f η where
  symmetricLabelNoise := fun _ => rfl
  eta_le_one := hη

theorem symLabelNoise_apply_singleton {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ f η) (x : X) (y : Y) :
    κ x {y} = (1 - η) * (if y = f x then 1 else 0) + η * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [hG.symmetricLabelNoise x, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
    uniformOn_univ, Measure.count_singleton' (measurableSet_singleton y), one_div]
  congr 1
  by_cases hy : y = f x <;> simp [hy, eq_comm]

theorem dataLaw_symLabelNoise_singleton {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {f : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ f η) (x : X) (y : Y) :
    dataLaw (uniformOn (Set.univ : Set X)) κ {(x, y)} =
      (Fintype.card X : ℝ≥0∞)⁻¹ * κ x {y} := by
  have : IsMarkovKernel κ := hG.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  unfold dataLaw
  rw [Measure.compProd_apply (measurableSet_singleton (x, y)), lintegral_fintype]
  have hterm : ∀ a : X,
      κ a (Prod.mk a ⁻¹' {(x, y)}) * uniformOn (Set.univ : Set X) {a} =
        if a = x then (Fintype.card X : ℝ≥0∞)⁻¹ * κ x {y} else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax
      have hpre : Prod.mk a ⁻¹' ({(a, y)} : Set (X × Y)) = {y} := by ext b; simp
      simp only [↓reduceIte, hpre, uniformOn_univ,
        Measure.count_singleton' (measurableSet_singleton a), one_div, mul_comm]
    · have hpre : Prod.mk a ⁻¹' ({(x, y)} : Set (X × Y)) = ∅ := by ext b; simp [hax]
      simp only [hax, ↓reduceIte, hpre, measure_empty, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Exact `0-1` risk decomposition under `GuardedSymmetricLabelNoise`:**
for ANY finite nonempty input space `X`, finite nonempty label space `Y`, guarded symmetric
label-noise kernel `κ` with target `fstar` and rate `η ≤ 1`, and ANY predictor `h : X → Y`:
`risk(h) = η * (|Y| - 1) / |Y| + (1 - η) * disagreeFrac h fstar`. -/
theorem symLabelNoise_zeroOne_risk_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) (h : X → Y) :
    StatLean.StatisticalLearning.risk
        (dataLaw (uniformOn (Set.univ : Set X)) κ) zeroOnePointLoss h =
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) +
        (1 - η.toReal) * disagreeFrac h fstar := by
  have : IsMarkovKernel κ := hG.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ := dataLaw (uniformOn (Set.univ : Set X)) κ
  have : IsProbabilityMeasure ρ := by dsimp only [ρ, dataLaw]; infer_instance
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG.eta_le_one
  have h1η_top : 1 - η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have h01 : ∀ z : X × Y, zeroOnePointLoss h z = 0 ∨ zeroOnePointLoss h z = 1 := fun z => by
    unfold zeroOnePointLoss; split_ifs <;> simp
  have hrisk_eq : StatLean.StatisticalLearning.risk ρ zeroOnePointLoss h =
      ρ.real {z : X × Y | h z.1 ≠ z.2} := by
    rw [OpenTheory.BinomialTail.risk_eq_measureReal h01 (measurable_of_countable _)]
    congr 1; ext z; unfold zeroOnePointLoss; by_cases hz : h z.1 = z.2 <;> simp [hz]
  rw [hrisk_eq]
  have hmeas_err : ρ {z : X × Y | h z.1 ≠ z.2} =
      (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x : X, κ x ({h x}ᶜ) := by
    dsimp only [ρ, dataLaw]
    rw [Measure.compProd_apply (Set.toFinite _).measurableSet, lintegral_fintype]
    have hterm : ∀ x : X,
        κ x (Prod.mk x ⁻¹' {z : X × Y | h z.1 ≠ z.2}) * uniformOn (Set.univ : Set X) {x} =
          (Fintype.card X : ℝ≥0∞)⁻¹ * κ x ({h x}ᶜ) := by
      intro x
      have hpre : Prod.mk x ⁻¹' {z : X × Y | h z.1 ≠ z.2} = ({h x} : Set Y)ᶜ := by
        ext y; simp [ne_comm]
      rw [hpre, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton x),
        one_div, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
  have hslice : ∀ x : X,
      (κ x ({h x}ᶜ)).toReal =
        η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) +
          if h x ≠ fstar x then (1 - η.toReal) else 0 := by
    intro x
    have : IsProbabilityMeasure (κ x) := hG.isProbabilityMeasure_apply x
    rw [measure_compl (measurableSet_singleton (h x)) (measure_ne_top (κ x) _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      symLabelNoise_apply_singleton hG x (h x)]
    have hY_ne0 : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hY_ne0),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hG.eta_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hxf : h x = fstar x
    · simp only [hxf, ↓reduceIte, ENNReal.toReal_one, mul_one, ne_eq, not_true_eq_false, add_zero]
      field_simp [hYpos.ne']; ring
    · simp only [hxf, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add, ne_eq, not_false_eq_true]
      field_simp [hYpos.ne']; ring
  have hXinv_top : (Fintype.card X : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [Measure.real, hmeas_err, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => measure_ne_top (κ x) _)]
  simp_rw [hslice, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter (fun x : X => h x ≠ fstar x)).card = disagreeCount h fstar := rfl
  rw [hcnt, mul_add]
  unfold disagreeFrac
  field_simp [hXpos.ne', hYpos.ne']

/-- Exact `0-1` risk of the true target `fstar` under `GuardedSymmetricLabelNoise`. -/
theorem symLabelNoise_zeroOne_risk_target {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) :
    StatLean.StatisticalLearning.risk
        (dataLaw (uniformOn (Set.univ : Set X)) κ) zeroOnePointLoss fstar =
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) := by
  rw [symLabelNoise_zeroOne_risk_eq hG fstar]
  have h0 : disagreeFrac fstar fstar = 0 := by simp [disagreeFrac, disagreeCount, disagreeSet]
  rw [h0, mul_zero, add_zero]

/-- **Exact Bayes risk under `GuardedSymmetricLabelNoise`:** `fstar` is Bayes-optimal for ALL
`η ≤ 1`, with `bayesRisk = risk(fstar) = η * (|Y| - 1) / |Y|` and exact excess risk
`risk(h) - bayesRisk = (1 - η) * disagreeFrac h fstar`. -/
theorem symLabelNoise_bayesRisk_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ : Kernel X Y} {fstar : X → Y} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ fstar η) :
    StatLean.StatisticalLearning.bestRisk
        (dataLaw (uniformOn (Set.univ : Set X)) κ) {g : X → Y | Measurable g} zeroOnePointLoss =
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) := by
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have hge : ∀ g : X → Y,
      η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) ≤
        StatLean.StatisticalLearning.risk
          (dataLaw (uniformOn (Set.univ : Set X)) κ) zeroOnePointLoss g := by
    intro g
    rw [symLabelNoise_zeroOne_risk_eq hG g]
    have hnn : 0 ≤ (1 - η.toReal) * disagreeFrac g fstar :=
      mul_nonneg (by linarith) (disagreeFrac_nonneg g fstar)
    linarith
  unfold StatLean.StatisticalLearning.bestRisk
  apply le_antisymm
  · refine csInf_le ⟨η.toReal * ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ), ?_⟩ ?_
    · rintro _ ⟨g, -, rfl⟩; exact hge g
    · exact ⟨fstar, measurable_of_countable _, symLabelNoise_zeroOne_risk_target hG⟩
  · refine le_csInf ⟨_, ⟨fstar, measurable_of_countable _, rfl⟩⟩ ?_
    rintro _ ⟨g, -, rfl⟩; exact hge g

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
    StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ) n
        {d | ε < disagreeFrac (erm d) fstar} ≤
      ENNReal.ofReal (2 * (H.card : ℝ) * Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)) := by
  have : IsMarkovKernel κ := hG.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ := dataLaw (uniformOn (Set.univ : Set X)) κ
  have : IsProbabilityMeasure ρ := by dsimp only [ρ, dataLaw]; infer_instance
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
    StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ) n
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

/-- **Exact 1-sample TV distance under `GuardedSymmetricLabelNoise`:**
`tvDist ρ₁ ρ₂ = (1 - η) * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_tvDist_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η) :
    Probability.tvDist
        (dataLaw (uniformOn (Set.univ : Set X)) κ₁)
        (dataLaw (uniformOn (Set.univ : Set X)) κ₂) =
      ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := dataLaw (uniformOn (Set.univ : Set X)) κ₁
  let ρ₂ := dataLaw (uniformOn (Set.univ : Set X)) κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁, dataLaw]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂, dataLaw]; infer_instance
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have h1η_top : 1 - η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  have hY_ne0 : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hX_ne0 : (Fintype.card X : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hpt_diff : ∀ x : X, ∀ y : Y,
      (ρ₁ {(x, y)}).toReal - (ρ₂ {(x, y)}).toReal =
        (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
          ((if y = f₁ x then (1 : ℝ) else 0) - (if y = f₂ x then 1 else 0)) := by
    intro x y
    dsimp only [ρ₁, ρ₂]
    rw [dataLaw_symLabelNoise_singleton hG₁ x y, dataLaw_symLabelNoise_singleton hG₂ x y,
      symLabelNoise_apply_singleton hG₁ x y, symLabelNoise_apply_singleton hG₂ x y,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hY_ne0),
      ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hY_ne0)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hG₁.eta_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
    have hif : ∀ (b : Prop) [Decidable b], ((if b then (1 : ℝ≥0∞) else 0)).toReal =
        if b then (1 : ℝ) else 0 := fun b _ => by split_ifs <;> simp
    rw [hif, hif]
    ring
  have hmeas_sum : ∀ (P : Measure (X × Y)) [IsFiniteMeasure P] (A : Set (X × Y)),
      (P A).toReal = ∑ x : X, ∑ y : Y, if (x, y) ∈ A then (P {(x, y)}).toReal else 0 := by
    intro P _ A
    have hA : A = ⋃ z ∈ Finset.univ.filter (fun z : X × Y => z ∈ A), ({z} : Set (X × Y)) := by
      ext z; simp
    have hsum : P A = ∑ z ∈ Finset.univ.filter (fun z : X × Y => z ∈ A), P {z} := by
      conv_lhs => rw [hA]
      rw [measure_biUnion_finset (fun z₁ _ z₂ _ hne => Set.disjoint_singleton.mpr hne)
        (fun z _ => measurableSet_singleton z)]
    rw [hsum, ENNReal.toReal_sum (fun z _ => measure_ne_top P {z}), Finset.sum_filter,
      Fintype.sum_prod_type]
  apply le_antisymm
  · refine iSup₂_le fun A _ => ?_
    rw [hmeas_sum ρ₁ A, hmeas_sum ρ₂ A, ← Finset.sum_sub_distrib]
    have hinner_abs : ∀ x : X,
        |(∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
          (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0)| ≤
          if f₁ x ≠ f₂ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0 := by
      intro x
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ y : Y,
          (if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
            (if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0) =
          (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
            ((if (x, y) ∈ A ∧ y = f₁ x then (1 : ℝ) else 0) -
              (if (x, y) ∈ A ∧ y = f₂ x then 1 else 0)) := by
        intro y
        by_cases hA : (x, y) ∈ A
        · simp only [hA, ↓reduceIte, true_and, hpt_diff x y]
        · simp [hA]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hs1 : ∑ y : Y, (if (x, y) ∈ A ∧ y = f₁ x then (1 : ℝ) else 0) =
          if (x, f₁ x) ∈ A then 1 else 0 := by
        have h1 : ∀ y : Y, (if (x, y) ∈ A ∧ y = f₁ x then (1 : ℝ) else 0) =
            if y = f₁ x then (if (x, f₁ x) ∈ A then (1 : ℝ) else 0) else 0 := by
          intro y; by_cases hy : y = f₁ x <;> simp [hy]
        simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs2 : ∑ y : Y, (if (x, y) ∈ A ∧ y = f₂ x then (1 : ℝ) else 0) =
          if (x, f₂ x) ∈ A then 1 else 0 := by
        have h1 : ∀ y : Y, (if (x, y) ∈ A ∧ y = f₂ x then (1 : ℝ) else 0) =
            if y = f₂ x then (if (x, f₂ x) ∈ A then (1 : ℝ) else 0) else 0 := by
          intro y; by_cases hy : y = f₂ x <;> simp [hy]
        simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs1, hs2]
      by_cases hfx : f₁ x = f₂ x
      · simp [hfx]
      · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte, abs_mul,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hXpos.le) h1η_nn)]
        have h1 : |(if (x, f₁ x) ∈ A then (1 : ℝ) else 0) -
            (if (x, f₂ x) ∈ A then 1 else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        nlinarith [mul_nonneg (inv_nonneg.mpr hXpos.le) h1η_nn]
    have habs : |∑ x : X, ((∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
          (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0))| ≤
        (1 - η.toReal) * disagreeFrac f₁ f₂ := by
      calc |∑ x : X, ((∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
              (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0))|
          ≤ ∑ x : X, |(∑ y : Y, if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
              (∑ y : Y, if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X, (if f₁ x ≠ f₂ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0) :=
            Finset.sum_le_sum fun x _ => hinner_abs x
        _ = (disagreeCount f₁ f₂ : ℝ) * ((Fintype.card X : ℝ)⁻¹ * (1 - η.toReal)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
        _ = (1 - η.toReal) * disagreeFrac f₁ f₂ := by
            unfold disagreeFrac; field_simp [hXpos.ne']
    exact ENNReal.ofReal_le_ofReal habs
  · let A : Set (X × Y) := {z | z.2 = f₁ z.1 ∧ f₁ z.1 ≠ f₂ z.1}
    have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
    have hdiff : (ρ₁ A).toReal - (ρ₂ A).toReal = (1 - η.toReal) * disagreeFrac f₁ f₂ := by
      rw [hmeas_sum ρ₁ A, hmeas_sum ρ₂ A, ← Finset.sum_sub_distrib]
      trans (∑ x : X, if f₁ x ≠ f₂ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        by_cases hfx : f₁ x = f₂ x
        · simp only [ne_eq, hfx, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hnotA : (x, y) ∉ A := by simp [A, hfx]
          simp [hnotA]
        · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte]
          have hterm : ∀ y : Y,
              (if (x, y) ∈ A then (ρ₁ {(x, y)}).toReal else 0) -
                (if (x, y) ∈ A then (ρ₂ {(x, y)}).toReal else 0) =
              if y = f₁ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0 := by
            intro y
            by_cases hy : y = f₁ x
            · subst hy
              have hmem : (x, f₁ x) ∈ A := ⟨rfl, hfx⟩
              simp [hmem, hpt_diff x (f₁ x), hfx]
            · have hnotA : (x, y) ∉ A := fun h => hy h.1
              simp [hnotA, hy]
          trans (∑ y : Y, if y = f₁ x then (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) else 0)
          · refine Finset.sum_congr rfl fun y _ => ?_
            convert hterm y
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (disagreeCount f₁ f₂ : ℝ) * ((Fintype.card X : ℝ)⁻¹ * (1 - η.toReal)) = _
        unfold disagreeFrac
        field_simp [hXpos.ne']
    have hnn : 0 ≤ (1 - η.toReal) * disagreeFrac f₁ f₂ :=
      mul_nonneg h1η_nn (disagreeFrac_nonneg f₁ f₂)
    calc ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂)
        = ENNReal.ofReal |(ρ₁ A).toReal - (ρ₂ A).toReal| := by
          rw [hdiff, abs_of_nonneg hnn]
      _ ≤ Probability.tvDist ρ₁ ρ₂ := abs_measure_real_sub_le_tvDist ρ₁ ρ₂ hA_meas

/-- **`n`-sample TV upper bound under `GuardedSymmetricLabelNoise`:**
`tvDist (sampleLaw ρ₁ n) (sampleLaw ρ₂ n) ≤ n * (1 - η) * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_tvDist_le {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η) (n : ℕ) :
    Probability.tvDist
        (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n)
        (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n) ≤
      ENNReal.ofReal ((n : ℝ) * (1 - η.toReal) * disagreeFrac f₁ f₂) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have : IsProbabilityMeasure (dataLaw (uniformOn (Set.univ : Set X)) κ₁) := by
    unfold dataLaw; infer_instance
  have : IsProbabilityMeasure (dataLaw (uniformOn (Set.univ : Set X)) κ₂) := by
    unfold dataLaw; infer_instance
  have h1η_nn : 0 ≤ 1 - η.toReal := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rw [ENNReal.toReal_one] at h; linarith
  calc Probability.tvDist
          (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n)
          (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n)
      ≤ (n : ℝ≥0∞) * Probability.tvDist
          (dataLaw (uniformOn (Set.univ : Set X)) κ₁)
          (dataLaw (uniformOn (Set.univ : Set X)) κ₂) := tvDist_sampleLaw_le _ _ n
    _ = (n : ℝ≥0∞) * ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂) := by
        rw [symLabelNoise_tvDist_eq hG₁ hG₂]
    _ = ENNReal.ofReal ((n : ℝ) * (1 - η.toReal) * disagreeFrac f₁ f₂) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]

/-! ### KL Tensorization and Exact Symmetric-Label-Noise KL Divergence -/

/-- **Subadditivity / tensorization of KL divergence for product measures:**
`klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ klDiv μ₁ ν₁ + klDiv μ₂ ν₂`. -/
theorem klDiv_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    InformationTheory.klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      InformationTheory.klDiv μ₁ ν₁ + InformationTheory.klDiv μ₂ ν₂ := by
  have : IsMarkovKernel (Kernel.const α μ₂) := ⟨fun _ => inferInstance⟩
  have : IsMarkovKernel (Kernel.const α ν₂) := ⟨fun _ => inferInstance⟩
  have : IsMarkovKernel (Kernel.const β μ₁) := ⟨fun _ => inferInstance⟩
  rw [← Measure.compProd_const (μ := μ₁) (ν := μ₂),
    ← Measure.compProd_const (μ := ν₁) (ν := ν₂),
    InformationTheory.klDiv_compProd_eq_add μ₁ ν₁ (Kernel.const α μ₂) (Kernel.const α ν₂)]
  refine add_le_add le_rfl ?_
  rw [Measure.compProd_const, Measure.compProd_const,
    ← Measure.prod_swap (μ := μ₂) (ν := μ₁), ← Measure.prod_swap (μ := ν₂) (ν := μ₁)]
  calc InformationTheory.klDiv ((μ₂.prod μ₁).map Prod.swap) ((ν₂.prod μ₁).map Prod.swap)
      ≤ InformationTheory.klDiv (μ₂.prod μ₁) (ν₂.prod μ₁) :=
        InformationTheory.klDiv_map_le (μ₂.prod μ₁) (ν₂.prod μ₁) measurable_swap
    _ = InformationTheory.klDiv (μ₂ ⊗ₘ Kernel.const β μ₁) (ν₂ ⊗ₘ Kernel.const β μ₁) := by
        rw [Measure.compProd_const, Measure.compProd_const]
    _ = InformationTheory.klDiv μ₂ ν₂ :=
        InformationTheory.klDiv_compProd_left μ₂ ν₂ (Kernel.const β μ₁)

/-- **`n`-sample IID KL tensorization bound:**
`klDiv (sampleLaw μ n) (sampleLaw ν n) ≤ n * klDiv μ ν`. -/
theorem klDiv_sampleLaw_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    InformationTheory.klDiv
        (StatLean.StatisticalLearning.sampleLaw μ n)
        (StatLean.StatisticalLearning.sampleLaw ν n) ≤
      (n : ℝ≥0∞) * InformationTheory.klDiv μ ν := by
  unfold StatLean.StatisticalLearning.sampleLaw
  induction n with
  | zero =>
    have heq : Measure.pi (fun _ : Fin 0 => μ) = Measure.pi (fun _ : Fin 0 => ν) := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim y x) ▸ hx
        rw [huniv, measure_univ, measure_univ]
    rw [heq, InformationTheory.klDiv_self]; simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0
    have hmpμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0).symm e
    have hmpν := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm e
    have hmapμ : (μ.prod (Measure.pi fun _ : Fin k => μ)).map e.symm =
        Measure.pi (fun _ : Fin (k + 1) => μ) := by
      simpa [e, Fin.succAbove_zero] using hmpμ.map_eq
    have hmapν : (ν.prod (Measure.pi fun _ : Fin k => ν)).map e.symm =
        Measure.pi (fun _ : Fin (k + 1) => ν) := by
      simpa [e, Fin.succAbove_zero] using hmpν.map_eq
    calc InformationTheory.klDiv
            (Measure.pi fun _ : Fin (k + 1) => μ) (Measure.pi fun _ : Fin (k + 1) => ν)
        = InformationTheory.klDiv
            ((μ.prod (Measure.pi fun _ : Fin k => μ)).map e.symm)
            ((ν.prod (Measure.pi fun _ : Fin k => ν)).map e.symm) := by rw [hmapμ, hmapν]
      _ ≤ InformationTheory.klDiv
            (μ.prod (Measure.pi fun _ : Fin k => μ))
            (ν.prod (Measure.pi fun _ : Fin k => ν)) :=
          InformationTheory.klDiv_map_le _ _ e.symm.measurable
      _ ≤ InformationTheory.klDiv μ ν +
            InformationTheory.klDiv
              (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => ν) :=
          klDiv_prod_le μ ν _ _
      _ ≤ InformationTheory.klDiv μ ν + (k : ℝ≥0∞) * InformationTheory.klDiv μ ν :=
          add_le_add le_rfl ih
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * InformationTheory.klDiv μ ν := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **Exact 1-sample KL divergence under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
`klDiv ρ₁ ρ₂ = disagreeFrac f₁ f₂ * (1 - η) * log (1 + |Y| * (1 - η) / η)`. -/
theorem symLabelNoise_klDiv_eq {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) :
    InformationTheory.klDiv
        (dataLaw (uniformOn (Set.univ : Set X)) κ₁)
        (dataLaw (uniformOn (Set.univ : Set X)) κ₂) =
      ENNReal.ofReal (disagreeFrac f₁ f₂ * (1 - η.toReal) *
        Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := dataLaw (uniformOn (Set.univ : Set X)) κ₁
  let ρ₂ := dataLaw (uniformOn (Set.univ : Set X)) κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁, dataLaw]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂, dataLaw]; infer_instance
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have h1η_top : 1 - η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  have hXinv_ne0 : (Fintype.card X : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hYinv_ne0 : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hYinv_top : (Fintype.card Y : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  -- Positivity of `ρ₂ {z}` for every `z : X × Y`, giving `ρ₁ ≪ ρ₂` and exact RN derivative.
  have hρ₂_pos : ∀ z : X × Y, ρ₂ {z} ≠ 0 := by
    rintro ⟨x, y⟩
    dsimp only [ρ₂]
    rw [dataLaw_symLabelNoise_singleton hG₂ x y, symLabelNoise_apply_singleton hG₂ x y]
    refine mul_ne_zero hXinv_ne0 ?_
    intro h0
    have h2 : η * (Fintype.card Y : ℝ≥0∞)⁻¹ = 0 := (add_eq_zero.mp h0).2
    exact mul_ne_zero hη_pos.ne' hYinv_ne0 h2
  have h_ac : ρ₁ ≪ ρ₂ := by
    intro s hs
    have hempty : s = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have hle : ρ₂ {z} ≤ ρ₂ s := measure_mono (Set.singleton_subset_iff.mpr hz)
      rw [hs] at hle
      exact hρ₂_pos z (le_antisymm hle zero_le)
    rw [hempty, measure_empty]
  let g : X × Y → ℝ≥0∞ := fun z => ρ₁ {z} / ρ₂ {z}
  have hwd : ρ₂.withDensity g = ρ₁ := by
    refine Measure.ext_of_singleton fun z => ?_
    rw [withDensity_apply _ (measurableSet_singleton z),
      ← lintegral_indicator (measurableSet_singleton z), lintegral_fintype]
    have hterm : ∀ w : X × Y, ({z} : Set (X × Y)).indicator g w * ρ₂ {w} =
        if w = z then g z * ρ₂ {z} else 0 := by
      intro w; by_cases hw : w = z <;> simp [hw]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ENNReal.div_mul_cancel (hρ₂_pos z) (measure_ne_top ρ₂ {z})
  have hrn : ρ₁.rnDeriv ρ₂ =ᵐ[ρ₂] g := by
    rw [← hwd]
    exact Measure.rnDeriv_withDensity ρ₂ (measurable_of_countable g)
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac h_ac]
  have hcongr : ∫⁻ z, ENNReal.ofReal (klFun (ρ₁.rnDeriv ρ₂ z).toReal) ∂ρ₂ =
      ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂ρ₂ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with z hz
    rw [hz]
  rw [hcongr, lintegral_fintype]
  have htoReal_sum :
      ∑ z : X × Y, ENNReal.ofReal (klFun (g z).toReal) * ρ₂ {z} =
        ENNReal.ofReal (∑ z : X × Y, klFun (g z).toReal * (ρ₂ {z}).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ =>
      mul_nonneg (klFun_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.ofReal_mul (klFun_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (measure_ne_top ρ₂ {z})]
  rw [htoReal_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  set a : ℝ := (1 - η.toReal) + η.toReal / (Fintype.card Y : ℝ)
  set b : ℝ := η.toReal / (Fintype.card Y : ℝ)
  have hb_pos : 0 < b := div_pos hηR_pos hYpos
  have ha_pos : 0 < a := by dsimp only [a, b]; linarith
  have hab_ratio : a / b = 1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal := by
    dsimp only [a, b]
    field_simp [hYpos.ne', hηR_pos.ne']
    ring
  have hκ_toReal : ∀ {κ : Kernel X Y} {f : X → Y} (hG : GuardedSymmetricLabelNoise κ f η)
      (x : X) (y : Y),
      (κ x {y}).toReal = if y = f x then a else b := by
    intro κ f hG x y
    rw [symLabelNoise_apply_singleton hG x y,
      ENNReal.toReal_add (ENNReal.mul_ne_top h1η_top (by split_ifs <;> simp))
        (ENNReal.mul_ne_top hη_top hYinv_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hG.eta_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hy : y = f x
    · simp only [hy, ↓reduceIte, ENNReal.toReal_one, mul_one, a, div_eq_mul_inv]
    · simp only [hy, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_add, b, div_eq_mul_inv]
  have hρ_toReal : ∀ {κ : Kernel X Y} {f : X → Y} (hG : GuardedSymmetricLabelNoise κ f η)
      (x : X) (y : Y),
      (dataLaw (uniformOn (Set.univ : Set X)) κ {(x, y)}).toReal =
        (Fintype.card X : ℝ)⁻¹ * (if y = f x then a else b) := by
    intro κ f hG x y
    rw [dataLaw_symLabelNoise_singleton hG x y, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, hκ_toReal hG x y]
  have hg_toReal : ∀ (x : X) (y : Y),
      (g (x, y)).toReal = (if y = f₁ x then a else b) / (if y = f₂ x then a else b) := by
    intro x y
    dsimp only [g, ρ₁, ρ₂]
    rw [ENNReal.toReal_div, hρ_toReal hG₁ x y, hρ_toReal hG₂ x y]
    field_simp [hXpos.ne']
  have hslice : ∀ x : X,
      ∑ y : Y, klFun (g (x, y)).toReal * (ρ₂ {(x, y)}).toReal =
        if f₁ x ≠ f₂ x then
          (Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
            Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)
        else 0 := by
    intro x
    by_cases hfx : f₁ x = f₂ x
    · simp only [ne_eq, hfx, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hg_toReal x y, hfx]
      have hdiv : (if y = f₂ x then a else b) / (if y = f₂ x then a else b) = 1 :=
        div_self (by split_ifs <;> positivity)
      rw [hdiv, klFun_one, zero_mul]
    · simp only [ne_eq, hfx, not_false_eq_true, ↓reduceIte]
      have hsub : ({f₁ x, f₂ x} : Finset Y) ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ y ∈ (Finset.univ : Finset Y), y ∉ ({f₁ x, f₂ x} : Finset Y) →
          klFun (g (x, y)).toReal * (ρ₂ {(x, y)}).toReal = 0 := by
        intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [hg_toReal x y, hy.1, hy.2, ↓reduceIte, div_self hb_pos.ne', klFun_one, zero_mul]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hfx,
        hg_toReal x (f₁ x), hg_toReal x (f₂ x),
        show (ρ₂ {(x, f₁ x)}).toReal = (Fintype.card X : ℝ)⁻¹ * b by
          dsimp only [ρ₂]; simp only [hρ_toReal hG₂ x (f₁ x), hfx, ↓reduceIte],
        show (ρ₂ {(x, f₂ x)}).toReal = (Fintype.card X : ℝ)⁻¹ * a by
          dsimp only [ρ₂]; simp only [hρ_toReal hG₂ x (f₂ x), ↓reduceIte]]
      simp only [hfx, Ne.symm hfx, ↓reduceIte]
      unfold klFun
      have hlog_inv : Real.log (b / a) = -Real.log (a / b) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      have hcomb : (a / b * Real.log (a / b) + 1 - a / b) * ((Fintype.card X : ℝ)⁻¹ * b) +
          (b / a * -Real.log (a / b) + 1 - b / a) * ((Fintype.card X : ℝ)⁻¹ * a) =
          (Fintype.card X : ℝ)⁻¹ * (a - b) * Real.log (a / b) := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      rw [hcomb, hab_ratio]
      have hab_sub : a - b = 1 - η.toReal := by dsimp only [a, b]; ring
      rw [hab_sub]
  simp_rw [hslice, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (disagreeCount f₁ f₂ : ℝ) *
    ((Fintype.card X : ℝ)⁻¹ * (1 - η.toReal) *
      Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)) = _
  unfold disagreeFrac
  field_simp [hXpos.ne']

/-- **Chi-squared 1-sample KL upper bound under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
`klDiv ρ₁ ρ₂ ≤ (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_klDiv_le {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) :
    InformationTheory.klDiv
        (dataLaw (uniformOn (Set.univ : Set X)) κ₁)
        (dataLaw (uniformOn (Set.univ : Set X)) κ₂) ≤
      ENNReal.ofReal
        (((Fintype.card Y : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) := by
  rw [symLabelNoise_klDiv_eq hG₁ hG₂ hη_pos]
  refine ENNReal.ofReal_le_ofReal ?_
  have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
  have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu_nn : 0 ≤ (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal := by positivity
  have hlog_le : Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal) ≤
      (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)
    linarith
  calc disagreeFrac f₁ f₂ * (1 - η.toReal) *
          Real.log (1 + (Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal)
      ≤ disagreeFrac f₁ f₂ * (1 - η.toReal) *
          ((Fintype.card Y : ℝ) * (1 - η.toReal) / η.toReal) :=
        mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (disagreeFrac_nonneg f₁ f₂) h1η_nn)
    _ = ((Fintype.card Y : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂ := by ring

/-- **`n`-sample KL upper bound under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
`klDiv (sampleLaw ρ₁ n) (sampleLaw ρ₂ n) ≤ n * (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂`. -/
theorem symLabelNoise_sampleLaw_klDiv_le {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) (n : ℕ) :
    InformationTheory.klDiv
        (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n)
        (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n) ≤
      ENNReal.ofReal ((n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
        (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have : IsProbabilityMeasure (dataLaw (uniformOn (Set.univ : Set X)) κ₁) := by
    unfold dataLaw; infer_instance
  have : IsProbabilityMeasure (dataLaw (uniformOn (Set.univ : Set X)) κ₂) := by
    unfold dataLaw; infer_instance
  calc InformationTheory.klDiv
          (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n)
          (StatLean.StatisticalLearning.sampleLaw (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n)
      ≤ (n : ℝ≥0∞) * InformationTheory.klDiv
          (dataLaw (uniformOn (Set.univ : Set X)) κ₁)
          (dataLaw (uniformOn (Set.univ : Set X)) κ₂) := klDiv_sampleLaw_le _ _ n
    _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal
          (((Fintype.card Y : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) :=
        mul_le_mul_of_nonneg_left (symLabelNoise_klDiv_le hG₁ hG₂ hη_pos) zero_le
    _ = ENNReal.ofReal ((n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
          (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; ring

/-- **KL Le Cam two-point minimax lower bound under `GuardedSymmetricLabelNoise` (`0 < η ≤ 1`):**
combining `leCam_two_point_kl` (Pinsker's inequality) with `symLabelNoise_sampleLaw_klDiv_le`,
whenever `n * (|Y| / η) * (1 - η)² * disagreeFrac f₁ f₂ ≤ 1 / 2`, EVERY estimator `A` suffers:
(1) exact-recovery error `≥ 1 / 4` (for `f₁ ≠ f₂`),
(2) expected 0-1 disagreement `≥ disagreeFrac f₁ f₂ / 4`, and
(3) expected excess 0-1 risk `≥ (1 - η) * disagreeFrac f₁ f₂ / 4`,
yielding the sharp `Ω(η / (|Y| * (1 - η)² * disagreeFrac f₁ f₂))` sample-complexity lower bound. -/
theorem symLabelNoise_leCam_lower_bound {X Y : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {κ₁ κ₂ : Kernel X Y} {f₁ f₂ : X → Y} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ f₁ η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ f₂ η)
    (hη_pos : 0 < η) (hne : f₁ ≠ f₂) {n : ℕ}
    (hn_small : (n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
      (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂ ≤ 1 / 2)
    (A : (Fin n → X × Y) → (X → Y)) :
    ENNReal.ofReal (1 / 4) ≤
      max (StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n {d | A d ≠ f₁})
          (StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n {d | A d ≠ f₂}) ∧
    ENNReal.ofReal (disagreeFrac f₁ f₂ / 4) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₁)
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₂)
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n) ∧
    ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 4) ≤
      max (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set X)) κ₁) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set X)) κ₁) zeroOnePointLoss f₁)
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set X)) κ₁) n)
          (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set X)) κ₂) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set X)) κ₂) zeroOnePointLoss f₂)
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set X)) κ₂) n) := by
  have : IsMarkovKernel κ₁ := hG₁.isMarkovKernel
  have : IsMarkovKernel κ₂ := hG₂.isMarkovKernel
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set X)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let ρ₁ := dataLaw (uniformOn (Set.univ : Set X)) κ₁
  let ρ₂ := dataLaw (uniformOn (Set.univ : Set X)) κ₂
  have : IsProbabilityMeasure ρ₁ := by dsimp only [ρ₁, dataLaw]; infer_instance
  have : IsProbabilityMeasure ρ₂ := by dsimp only [ρ₂, dataLaw]; infer_instance
  let S₁ := StatLean.StatisticalLearning.sampleLaw ρ₁ n
  let S₂ := StatLean.StatisticalLearning.sampleLaw ρ₂ n
  have : IsProbabilityMeasure S₁ := by dsimp only [S₁, StatLean.StatisticalLearning.sampleLaw]; infer_instance
  have : IsProbabilityMeasure S₂ := by dsimp only [S₂, StatLean.StatisticalLearning.sampleLaw]; infer_instance
  have hkl_le := symLabelNoise_sampleLaw_klDiv_le hG₁ hG₂ hη_pos n
  have hkl_ne_top : InformationTheory.klDiv S₁ S₂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_real : (InformationTheory.klDiv S₁ S₂).toReal ≤ 1 / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    have hnn : 0 ≤ (n : ℝ) * ((Fintype.card Y : ℝ) / η.toReal) *
        (1 - η.toReal) ^ 2 * disagreeFrac f₁ f₂ := by
      have hη_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG₁.eta_le_one
      have hηR_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
      have hdn := disagreeFrac_nonneg f₁ f₂
      positivity
    rw [ENNReal.toReal_ofReal hnn] at h1
    exact h1.trans hn_small
  have hsqrt_le : Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2) ≤ 1 / 2 := by
    calc Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have h1sub : ENNReal.ofReal (1 / 2) ≤
      1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2)) := by
    have hsub := tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hsqrt_le) (1 : ℝ≥0∞)
    have hid : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]; norm_num
    rwa [hid] at hsub
  have hη1 : η.toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hG₁.eta_le_one
    rwa [ENNReal.toReal_one] at h
  have h1η_nn : 0 ≤ 1 - η.toReal := sub_nonneg.mpr hη1
  refine ⟨?_, ?_, ?_⟩
  · let L₁ : (X → Y) → ℝ := fun g => if g = f₁ then 0 else 1
    let L₂ : (X → Y) → ℝ := fun g => if g = f₂ then 0 else 1
    have hsep : ∀ g, (1 : ℝ) ≤ L₁ g + L₂ g := by
      intro g; dsimp only [L₁, L₂]
      by_cases h1 : g = f₁
      · simp [h1, hne]
      · split_ifs <;> norm_num
    have hlc := leCam_two_point_kl S₁ S₂ hkl_ne_top (h := A) (L₁ := L₁) (L₂ := L₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    have hint1 : ∫⁻ d, ENNReal.ofReal (L₁ (A d)) ∂S₁ = S₁ {d | A d ≠ f₁} := by
      have hind : (fun d => ENNReal.ofReal (L₁ (A d))) = ({d | A d ≠ f₁} : Set _).indicator 1 := by
        funext d; by_cases h1 : A d = f₁ <;> simp [L₁, h1]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    have hint2 : ∫⁻ d, ENNReal.ofReal (L₂ (A d)) ∂S₂ = S₂ {d | A d ≠ f₂} := by
      have hind : (fun d => ENNReal.ofReal (L₂ (A d))) = ({d | A d ≠ f₂} : Set _).indicator 1 := by
        funext d; by_cases h2 : A d = f₂ <;> simp [L₂, h2]
      rw [hind, lintegral_indicator_one (Set.toFinite _).measurableSet]
    rw [hint1, hint2] at hlc
    calc ENNReal.ofReal (1 / 4)
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (1 / 2) *
            (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2))) := by
          gcongr
      _ ≤ max (S₁ {d | A d ≠ f₁}) (S₂ {d | A d ≠ f₂}) := hlc
  · have hsep : ∀ g, disagreeFrac f₁ f₂ ≤ disagreeFrac g f₁ + disagreeFrac g f₂ := fun g =>
      disagreeFrac_triangle f₁ f₂ g
    have hlc := leCam_two_point_kl S₁ S₂ hkl_ne_top (h := A)
      (L₁ := fun g => disagreeFrac g f₁) (L₂ := fun g => disagreeFrac g f₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    calc ENNReal.ofReal (disagreeFrac f₁ f₂ / 4)
        = ENNReal.ofReal (disagreeFrac f₁ f₂ / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by linarith [disagreeFrac_nonneg f₁ f₂])]; congr 1; ring
      _ ≤ ENNReal.ofReal (disagreeFrac f₁ f₂ / 2) *
            (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2))) := by
          gcongr
      _ ≤ max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₁) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) f₂) ∂S₂) := hlc
  · have hsep : ∀ g, (1 - η.toReal) * disagreeFrac f₁ f₂ ≤
        (StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss g -
          StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss f₁) +
        (StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss g -
          StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss f₂) := by
      intro g
      rw [symLabelNoise_zeroOne_risk_eq hG₁ g, symLabelNoise_zeroOne_risk_target hG₁,
        symLabelNoise_zeroOne_risk_eq hG₂ g, symLabelNoise_zeroOne_risk_target hG₂]
      have htri := disagreeFrac_triangle f₁ f₂ g
      nlinarith
    have hlc := leCam_two_point_kl S₁ S₂ hkl_ne_top (h := A)
      (L₁ := fun g => StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss g -
        StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss f₁)
      (L₂ := fun g => StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss g -
        StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss f₂)
      (measurable_of_countable _) (measurable_of_countable _) hsep
    calc ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 4)
        = ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by
            exact div_nonneg (mul_nonneg h1η_nn (disagreeFrac_nonneg f₁ f₂)) (by norm_num))]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((1 - η.toReal) * disagreeFrac f₁ f₂ / 2) *
            (1 - ENNReal.ofReal (Real.sqrt ((InformationTheory.klDiv S₁ S₂).toReal / 2))) := by
          gcongr
      _ ≤ max (∫⁻ d, ENNReal.ofReal
                (StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss (A d) -
                  StatLean.StatisticalLearning.risk ρ₁ zeroOnePointLoss f₁) ∂S₁)
              (∫⁻ d, ENNReal.ofReal
                (StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss (A d) -
                  StatLean.StatisticalLearning.risk ρ₂ zeroOnePointLoss f₂) ∂S₂) := hlc

end SymmetricLabelNoiseGeneral

/-! ## Section 4: Task 1 & Task 2 Instantiations of Symmetric Label Noise Theory -/

section SymmetricLabelNoiseInstances

variable {p q : ℕ} [NeZero p] [NeZero q]

/-! ### 4A: Task 1 (`RelabelledModularAddition`) under `GuardedSymmetricLabelNoise` -/

omit q [NeZero q] in
/-- **Task 1 exact risk & excess risk under `GuardedSymmetricLabelNoise`:**
for any permutation `π : Equiv.Perm (ZMod p)`, guarded symmetric label-noise kernel `κ` with
target `relabelTarget π` and rate `η ≤ 1`, and ANY predictor `h : ZMod p × ZMod p → ZMod p`:
(1) `risk(h) = η * (p - 1) / p + (1 - η) * disagreeFrac h (relabelTarget π)`,
(2) `bayesRisk = risk(relabelTarget π) = η * (p - 1) / p`, and
(3) `risk(h) - bayesRisk = (1 - η) * disagreeFrac h (relabelTarget π)`. -/
theorem task1_symLabelNoise_exact_excessRisk
    (π : Equiv.Perm (ZMod p)) {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ (relabelTarget π) η)
    (h : ZMod p × ZMod p → ZMod p) :
    StatLean.StatisticalLearning.risk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) zeroOnePointLoss h =
      η.toReal * ((p : ℝ) - 1) / (p : ℝ) + (1 - η.toReal) * disagreeFrac h (relabelTarget π) ∧
    StatLean.StatisticalLearning.bestRisk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ)
        {g : ZMod p × ZMod p → ZMod p | Measurable g} zeroOnePointLoss =
      η.toReal * ((p : ℝ) - 1) / (p : ℝ) ∧
    StatLean.StatisticalLearning.risk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) zeroOnePointLoss h -
      StatLean.StatisticalLearning.bestRisk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ)
        {g : ZMod p × ZMod p → ZMod p | Measurable g} zeroOnePointLoss =
      (1 - η.toReal) * disagreeFrac h (relabelTarget π) := by
  have hcard : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by rw [ZMod.card]
  have hr := symLabelNoise_zeroOne_risk_eq hG h
  have hb := symLabelNoise_bayesRisk_eq hG
  rw [hcard] at hr hb
  refine ⟨hr, hb, ?_⟩
  rw [hr, hb]; ring

omit q [NeZero q] in
/-- **Task 1 ERM PAC bound under `GuardedSymmetricLabelNoise` (`η < 1`):**
for `1 ≤ n`, `0 < ε`, and any empirical 0-1 risk minimizer `erm` over `hypothesisClass p`:
`Pr[disagreeFrac (erm d) (relabelTarget π) > ε]`
`≤ 2 * (p! / φ(p)) * exp (-n * (1 - η)² * ε² / 2)`. -/
theorem task1_symLabelNoise_erm_pac_bound
    (π : Equiv.Perm (ZMod p)) {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ (relabelTarget π) η) (hη : η < 1)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p))
    (herm_mem : ∀ d, erm d ∈ hypothesisClass p)
    (herm_min : ∀ d, ∀ h ∈ hypothesisClass p,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) n
        {d | ε < disagreeFrac (erm d) (relabelTarget π)} ≤
      ENNReal.ofReal
        (2 * ((Nat.factorial p / Nat.totient p : ℕ) : ℝ) *
          Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)) := by
  let H : Finset (ZMod p × ZMod p → ZMod p) := Finset.univ.image (relabelTarget (p := p))
  have hmem_iff : ∀ h : ZMod p × ZMod p → ZMod p, h ∈ H ↔ h ∈ hypothesisClass p := fun h => by
    simp [H, hypothesisClass, Set.mem_range]
  have hH_card : H.card = Nat.factorial p / Nat.totient p := by
    have himg : H.card = Nat.card (hypothesisClass p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext h; simpa using hmem_iff h
    rw [himg, card_hypothesisClass p]
  have hpac := symLabelNoise_minEmpErr_pac_bound hG hη H
    ((hmem_iff _).mpr ⟨π, rfl⟩) hn hε erm
    (fun d => (hmem_iff _).mpr (herm_mem d))
    (fun d h hh => herm_min d h ((hmem_iff h).mp hh))
  rwa [hH_card] at hpac

omit q [NeZero q] in
/-- **Task 1 KL Le Cam `Ω(η / (1 - η)²)` minimax lower bound under `GuardedSymmetricLabelNoise`:**
for `p ≥ 5`, distinct `u ≠ v`, `0 < η ≤ 1`, and ANY sample size `n` satisfying
`12 * n * (1 - η)² ≤ η` (i.e. `n ≤ η / (12 * (1 - η)²)` for `η < 1`), EVERY estimator `A` suffers:
(1) minimax exact-recovery error `≥ 1 / 4`,
(2) minimax expected 0-1 disagreement `≥ (p - 4) / (2 * p²)`, and
(3) minimax expected excess 0-1 risk `≥ (1 - η) * (p - 4) / (2 * p²)`. -/
theorem task1_symLabelNoise_leCam_lower_bound
    (hp5 : 5 ≤ p) (π : Equiv.Perm (ZMod p)) {u v : ZMod p} (huv : u ≠ v)
    {κ₁ κ₂ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ (relabelTarget π) η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂ (relabelTarget (Equiv.swap u v * π)) η)
    (hη_pos : 0 < η) {n : ℕ}
    (hn_small : (n : ℝ) * (12 * (1 - η.toReal) ^ 2) ≤ η.toReal)
    (A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ENNReal.ofReal (1 / 4) ≤
      max (StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n
            {d | A d ≠ relabelTarget π})
          (StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n
            {d | A d ≠ relabelTarget (Equiv.swap u v * π)}) ∧
    ENNReal.ofReal (((p - 4 : ℕ) : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget π))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n)
          (∫⁻ d, ENNReal.ofReal (disagreeFrac (A d) (relabelTarget (Equiv.swap u v * π)))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n) ∧
    ENNReal.ofReal ((1 - η.toReal) * ((p - 4 : ℕ) : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁)
                zeroOnePointLoss (relabelTarget π))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n)
          (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂)
                zeroOnePointLoss (relabelTarget (Equiv.swap u v * π)))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n) := by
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
      (1 - η.toReal) ^ 2 * disagreeFrac (relabelTarget π) (relabelTarget (Equiv.swap u v * π)) ≤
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
  have hlc := symLabelNoise_leCam_lower_bound hG₁ hG₂ hη_pos hne hkl_small A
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

/-! ### 4B: Task 2 (`FoldedModularAddition`) under `GuardedSymmetricLabelNoise` -/

/-- **Task 2 exact risk & excess risk under `GuardedSymmetricLabelNoise`:**
for any `(π_in, π_out)`, guarded symmetric label-noise kernel `κ` with target
`relabelFoldedTarget π_in π_out` and rate `η ≤ 1`, and ANY predictor `h : ZMod p × ZMod p → ZMod q`:
(1) `risk(h) = η * (q - 1) / q + (1 - η) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)`,
(2) `bayesRisk = risk(relabelFoldedTarget π_in π_out) = η * (q - 1) / q`, and
(3) `risk(h) - bayesRisk = (1 - η) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)`. -/
theorem task2_symLabelNoise_exact_excessRisk
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {κ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η)
    (h : ZMod p × ZMod p → ZMod q) :
    StatLean.StatisticalLearning.risk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) zeroOnePointLoss h =
      η.toReal * ((q : ℝ) - 1) / (q : ℝ) +
        (1 - η.toReal) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
    StatLean.StatisticalLearning.bestRisk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ)
        {g : ZMod p × ZMod p → ZMod q | Measurable g} zeroOnePointLoss =
      η.toReal * ((q : ℝ) - 1) / (q : ℝ) ∧
    StatLean.StatisticalLearning.risk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) zeroOnePointLoss h -
      StatLean.StatisticalLearning.bestRisk
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ)
        {g : ZMod p × ZMod p → ZMod q | Measurable g} zeroOnePointLoss =
      (1 - η.toReal) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) := by
  have hcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by rw [ZMod.card]
  have hr := symLabelNoise_zeroOne_risk_eq hG h
  have hb := symLabelNoise_bayesRisk_eq hG
  rw [hcard, ← foldedDisagreeFrac_eq_disagreeFrac] at hr
  rw [hcard] at hb
  refine ⟨hr, hb, ?_⟩
  rw [hr, hb]; ring

/-- **Task 2 ERM PAC bound under `GuardedSymmetricLabelNoise` (`η < 1`):**
for primes `q < p`, `1 ≤ n`, `0 < ε`, and any empirical 0-1 risk minimizer `erm` over
`foldedHypothesisClass p q`:
`Pr[foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out) > ε]`
`≤ 2 * ((p! * q!) / 2) * exp (-n * (1 - η)² * ε² / 2)`. -/
theorem task2_symLabelNoise_erm_pac_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {κ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞}
    (hG : GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η) (hη : η < 1)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q)
    (herm_min : ∀ d, ∀ h ∈ foldedHypothesisClass p q,
      StatLean.StatisticalLearning.empRisk zeroOnePointLoss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk zeroOnePointLoss d h) :
    StatLean.StatisticalLearning.sampleLaw
        (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ) n
        {d | ε < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        (2 * (((Nat.factorial p * Nat.factorial q) / 2 : ℕ) : ℝ) *
          Real.exp (-(n : ℝ) * (1 - η.toReal) ^ 2 * ε ^ 2 / 2)) := by
  have hevent :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ε < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} =
        {d | ε < disagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} := by
    ext d; simp [foldedDisagreeFrac_eq_disagreeFrac]
  rw [hevent, ← card_foldedHypothesisFinset_prime hp hq hqp]
  exact symLabelNoise_minEmpErr_pac_bound hG hη (foldedHypothesisFinset p q)
    ((mem_foldedHypothesisFinset _).mpr ⟨(π_in, π_out), rfl⟩) hn hε erm
    (fun d => (mem_foldedHypothesisFinset _).mpr (herm_mem d))
    (fun d h hh => herm_min d h ((mem_foldedHypothesisFinset h).mp hh))

/-- **Task 2 KL Le Cam `Ω(η * p² / (q² * (1 - η)²))` minimax lower bound under
`GuardedSymmetricLabelNoise`:** combining our sharp shift-`q` transposition
(`2 * q / p² ≤ foldedDisagreeFrac ≤ 4 * q / p²`) with `symLabelNoise_leCam_lower_bound`, for primes
`q < p` with `5 ≤ p`, `0 < η ≤ 1`, and ANY sample size `n` satisfying
`8 * n * q² * (1 - η)² ≤ η * p²` (i.e. `n ≤ η * p² / (8 * q² * (1 - η)²)` for `η < 1`),
EVERY estimator `A` suffers:
(1) minimax exact-recovery error `≥ 1 / 4`,
(2) minimax expected 0-1 disagreement `≥ q / (2 * p²)`, and
(3) minimax expected excess 0-1 risk `≥ (1 - η) * q / (2 * p²)`. -/
theorem task2_symLabelNoise_leCam_lower_bound
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp5 : 5 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {κ₁ κ₂ : Kernel (ZMod p × ZMod p) (ZMod q)} {η : ℝ≥0∞}
    (hG₁ : GuardedSymmetricLabelNoise κ₁ (relabelFoldedTarget π_in π_out) η)
    (hG₂ : GuardedSymmetricLabelNoise κ₂
      (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out) η)
    (hη_pos : 0 < η) {n : ℕ}
    (hn_small : (n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - η.toReal) ^ 2) ≤
      η.toReal * ((p : ℝ) * (p : ℝ)))
    (A : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ENNReal.ofReal (1 / 4) ≤
      max (StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n
            {d | A d ≠ relabelFoldedTarget π_in π_out})
          (StatLean.StatisticalLearning.sampleLaw
            (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n
            {d | A d ≠ relabelFoldedTarget
              (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out}) ∧
    ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n)
          (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
              (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n) ∧
    ENNReal.ofReal ((1 - η.toReal) * (q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
      max (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁)
                zeroOnePointLoss (relabelFoldedTarget π_in π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₁) n)
          (∫⁻ d, ENNReal.ofReal
            (StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) zeroOnePointLoss (A d) -
              StatLean.StatisticalLearning.risk
                (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂)
                zeroOnePointLoss
                (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (q : ZMod p)) * π_in) π_out))
            ∂StatLean.StatisticalLearning.sampleLaw
              (dataLaw (uniformOn (Set.univ : Set (ZMod p × ZMod p))) κ₂) n) := by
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
  have hdis_le : disagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) ≤
      4 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) := by
    rw [← foldedDisagreeFrac_eq_disagreeFrac, foldedDisagreeFrac_symm]
    exact foldedDisagreeFrac_inputSwap_zero_q_le hp hq hqp π_in π_out
  have hdis_ge : 2 * (q : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      disagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) := by
    rw [← foldedDisagreeFrac_eq_disagreeFrac, foldedDisagreeFrac_symm]
    exact foldedDisagreeFrac_inputSwap_ge hp hq hqp hp5 π_in π_out huv
  have hkl_small : (n : ℝ) * ((Fintype.card (ZMod q) : ℝ) / η.toReal) *
      (1 - η.toReal) ^ 2 *
      disagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out) ≤ 1 / 2 := by
    rw [ZMod.card]
    calc (n : ℝ) * ((q : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 *
            disagreeFrac (relabelFoldedTarget π_in π_out) (relabelFoldedTarget π₂ π_out)
        ≤ (n : ℝ) * ((q : ℝ) / η.toReal) * (1 - η.toReal) ^ 2 *
            (4 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hdis_le (by positivity)
      _ = ((n : ℝ) * (8 * (q : ℝ) ^ 2 * (1 - η.toReal) ^ 2)) /
            (2 * (η.toReal * ((p : ℝ) * (p : ℝ)))) := by
          field_simp [hp_pos.ne', hηR_pos.ne']; ring
      _ ≤ (η.toReal * ((p : ℝ) * (p : ℝ))) / (2 * (η.toReal * ((p : ℝ) * (p : ℝ)))) :=
          div_le_div_of_nonneg_right hn_small (by positivity)
      _ = 1 / 2 := by field_simp [hp_pos.ne', hηR_pos.ne']
  have hlc := symLabelNoise_leCam_lower_bound hG₁ hG₂ hη_pos hne hkl_small A
  refine ⟨hlc.1, ?_, ?_⟩
  · have h2 : ENNReal.ofReal ((q : ℝ) / (2 * (p : ℝ) * (p : ℝ))) ≤
        ENNReal.ofReal (disagreeFrac (relabelFoldedTarget π_in π_out)
          (relabelFoldedTarget π₂ π_out) / 4) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (q : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
          (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right hdis_ge (by norm_num)
    simpa only [foldedDisagreeFrac_eq_disagreeFrac] using h2.trans hlc.2.1
  · refine (ENNReal.ofReal_le_ofReal ?_).trans hlc.2.2
    have h1 : (1 - η.toReal) * (q : ℝ) / (2 * (p : ℝ) * (p : ℝ)) =
        (1 - η.toReal) * (2 * (q : ℝ) / ((p : ℝ) * (p : ℝ))) / 4 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdis_ge h1η_nn) (by norm_num)

end SymmetricLabelNoiseInstances

end OpenTheory.Generative.Task2TightAndNoise
