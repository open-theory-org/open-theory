import Objects.Setup
import Objects.Derived
import Assumptions.Lattice
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Learner.Architecture
import Assumptions.Learner.Optimizer
import Foundations.Data.Foundation
import Foundations.Geometry.BallCover
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Uniform Loss Covers, Compact/Euclidean Ball Nets, and Finite-Class ERM

Layer 5 (`Theorems.Generalization.Covering`) grounds uniform covering-number generalization
directly onto `Objects.Setup.BatchSetup`, `Objects.Derived.{dataLaw, pointLossReal, realRisk,
realEmpRisk}`, `Assumptions.World.Sampling.IID`, `Assumptions.Learner.Objective.{Bounded01,
LipschitzInOutput}`, `Assumptions.Learner.Architecture.LipschitzInParams`,
`Assumptions.Learner.Optimizer.IsERM`, `Foundations.Geometry.BallCover`, and
`Problems.{Guarantees, Dominance}` — with zero legacy imports:

1. **Folded bounded-loss integrability & finite empirical-risk selection**
   (`bounded_loss_integrable`, `pointLossReal_integrable_of_bounded01`, `select`, `select_isERM`,
   `ermSelect`, `ermSelect_isERM`, `ermSelect_isOptimizerERM`);
2. **Deterministic cover transfer** (`risk_close`, `empirical_close`) and **uniform deviation over
   covered classes** (`uniform_deviation_tail`);
3. **Compact & Lipschitz parameter covers** (`compact_loss_cover`,
   `compact_loss_cover_of_lipschitz`) plus **explicit Euclidean / isometric ball covering bounds**
   (`euclideanBall_loss_cover`, `euclideanBall_uniform_deviation_tail`,
   `isometryEquiv_closedBall_uniform_deviation_tail`) directly reusing
   `Foundations.Geometry.BallCover`;
4. **Approximate-ERM oracle inequality** (`approx_learner_tail`) and finite-class ERM
   specializations (`approx_select_tail`, `select_tail`);
5. **First-class `Problems.TheoremFamily` exports & kernel-checked `Problems.Dominates` chain**
   showing covering uniform deviation and covering approximate ERM dominate finite-class ERM:
   `coveringUniformDeviationFamily ⪰ coveringApproxLearnerFamily ⪰ finiteApproxSelectFamily ⪰ finiteExactSelectFamily`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Foundations.Geometry
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open scoped BigOperators ENNReal NNReal

namespace OpenTheory.Theorems.Generalization.Covering

/-! ## 1. Folded Bounded-Loss Integrability & Exact Finite ERM Selection -/

/-- Any measurable uniformly bounded real function is integrable against any finite measure. -/
theorem bounded_loss_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (f : Z → ℝ) (b : ℝ)
    (hm : Measurable f) (hb : ∀ z, |f z| ≤ b) :
    Integrable f μ :=
  (integrable_const b).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hb z)

/-- Select an exact empirical risk minimizer from a nonempty finite parameter set `models`
(uses classical choice over real empirical risk; mathematical training semantics). -/
def select {Z Θ : Type*} {n : ℕ} (models : Finset Θ) (hne : models.Nonempty)
    (loss : Θ → Z → ℝ) (d : Fin n → Z) : Θ :=
  Classical.choose (models.exists_min_image (empRisk loss d) hne)

/-- `select` attains the minimum empirical risk over `models`. -/
theorem select_isERM {Z Θ : Type*} {n : ℕ} (models : Finset Θ) (hne : models.Nonempty)
    (loss : Θ → Z → ℝ) (d : Fin n → Z) :
    StatLean.StatisticalLearning.IsERM (↑models : Set Θ) loss d (select models hne loss d) :=
  Classical.choose_spec (models.exists_min_image (empRisk loss d) hne)

section SetupHelpers

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- Pointwise `[0, 1]` membership of `pointLossReal` under `Objective.Bounded01`. -/
theorem pointLossReal_mem_Icc (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have h01 := hloss (s.model θ z.1) z.2
  have hfin := hloss.finiteValued (s.model θ z.1) z.2
  refine ⟨EReal.toReal_nonneg h01.1, ?_⟩
  have hcoe : ((pointLossReal s θ z : ℝ) : EReal) = pointLoss s θ z :=
    EReal.coe_toReal hfin.2 hfin.1
  have hle : ((pointLossReal s θ z : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by
    rw [hcoe]
    exact h01.2
  exact EReal.coe_le_coe_iff.mp hle

/-- Integrability of `pointLossReal s θ` under `Objective.Bounded01` and a probability data law. -/
theorem pointLossReal_integrable_of_bounded01 (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)] (hloss : Objective.Bounded01 s.loss)
    (θ : Θ) (hm : Measurable (pointLossReal s θ)) :
    Integrable (pointLossReal s θ) (dataLaw s) :=
  bounded_loss_integrable (dataLaw s) (pointLossReal s θ) 1 hm fun z => by
    have hz := pointLossReal_mem_Icc s hloss θ z
    rw [abs_of_nonneg hz.1]
    exact hz.2

/-- Exact finite-class ERM selector specialized to a `BatchSetup`. -/
def ermSelect (s : BatchSetup X Y O Θ U n) (models : Finset Θ) (hne : models.Nonempty)
    (d : Fin n → X × Y) : Θ :=
  select models hne (pointLossReal s) d

/-- `ermSelect` minimizes `realEmpRisk s d` over `models`. -/
theorem ermSelect_isERM (s : BatchSetup X Y O Θ U n) (models : Finset Θ) (hne : models.Nonempty)
    (d : Fin n → X × Y) :
    StatLean.StatisticalLearning.IsERM (↑models : Set Θ) (pointLossReal s) d
      (ermSelect s models hne d) :=
  select_isERM models hne (pointLossReal s) d

/-- On a finite nonempty parameter space with `[0, 1]`-bounded loss, `ermSelect` over
`Finset.univ` is an exact `Assumptions.Learner.Optimizer.IsERM` (`ennEmpRisk` minimizer). -/
theorem ermSelect_isOptimizerERM [Fintype Θ] [Nonempty Θ] (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (d : Fin n → X × Y) :
    Optimizer.IsERM s d (ermSelect s Finset.univ Finset.univ_nonempty d) := by
  change ennEmpRisk s d (ermSelect s Finset.univ Finset.univ_nonempty d) =
    ⨅ θ' : Θ, ennEmpRisk s d θ'
  refine le_antisymm (le_iInf fun θ' => ?_) (iInf_le _ _)
  have h1 := ennEmpRisk_eq_ofReal_realEmpRisk s d (ermSelect s Finset.univ Finset.univ_nonempty d)
    (fun i => (hloss _ _).1) (fun i => (hloss.finiteValued _ _).2)
  have h2 := ennEmpRisk_eq_ofReal_realEmpRisk s d θ'
    (fun i => (hloss _ _).1) (fun i => (hloss.finiteValued _ _).2)
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal
    ((ermSelect_isERM s Finset.univ Finset.univ_nonempty d).2 θ' (Finset.mem_univ θ'))

/-! ## 2. Deterministic Cover Transfer & Uniform Deviation Bounds -/

/-- Uniform pointwise loss proximity `≤ ρ` transfers to population risk proximity `≤ ρ`. -/
theorem risk_close (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    {θ₁ θ₂ : Θ} {ρ : ℝ}
    (h1 : Integrable (pointLossReal s θ₁) (dataLaw s))
    (h2 : Integrable (pointLossReal s θ₂) (dataLaw s))
    (hc : ∀ z, |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ ρ) :
    |realRisk s θ₁ - realRisk s θ₂| ≤ ρ := by
  have hb := norm_integral_le_of_norm_le_const (μ := dataLaw s)
    (f := fun z => pointLossReal s θ₁ z - pointLossReal s θ₂ z)
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hc z)
  simpa [realRisk, StatLean.StatisticalLearning.risk, integral_sub h1 h2, Real.norm_eq_abs] using hb

/-- Uniform pointwise loss proximity `≤ ρ` transfers to empirical risk proximity `≤ ρ` for `n ≥ 1`. -/
theorem empirical_close (s : BatchSetup X Y O Θ U n) (hn : 1 ≤ n)
    (d : Fin n → X × Y) {θ₁ θ₂ : Θ} {ρ : ℝ}
    (hc : ∀ z, |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ ρ) :
    |realEmpRisk s d θ₁ - realEmpRisk s d θ₂| ≤ ρ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hs : |∑ i : Fin n, (pointLossReal s θ₁ (d i) - pointLossReal s θ₂ (d i))| ≤ (n : ℝ) * ρ := by
    calc |∑ i : Fin n, (pointLossReal s θ₁ (d i) - pointLossReal s θ₂ (d i))|
        ≤ ∑ i : Fin n, |pointLossReal s θ₁ (d i) - pointLossReal s θ₂ (d i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, ρ := Finset.sum_le_sum fun i _ => hc (d i)
      _ = (n : ℝ) * ρ := by simp
  unfold realEmpRisk StatLean.StatisticalLearning.empRisk
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, (pointLossReal s θ₁ (d i) - pointLossReal s θ₂ (d i))|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ρ) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ρ := by field_simp

/-- **Uniform deviation via a finite uniform loss cover**: a finite `ρ`-cover `models ⊆ K` controls
uniform deviation across the entire (possibly uncountable) class `K` on IID `[0, 1]`-loss data. -/
theorem uniform_deviation_tail (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (K : Set Θ) (models : Finset Θ)
    (hmodels : ∀ g ∈ models, g ∈ K)
    (hmeas : ∀ θ ∈ K, Measurable (pointLossReal s θ))
    (ρ ε : ℝ)
    (hcover : ∀ θ ∈ K, ∃ g ∈ models, ∀ z, |pointLossReal s θ z - pointLossReal s g z| ≤ ρ)
    (hn : 1 ≤ n) (hε : 0 < ε) :
    s.sampling {d | ∃ θ ∈ K, ε + 2 * ρ < |realEmpRisk s d θ - realRisk s θ|} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2)) := by
  have hi : ∀ θ ∈ K, Integrable (pointLossReal s θ) (dataLaw s) := fun θ hθ =>
    pointLossReal_integrable_of_bounded01 s hloss θ (hmeas θ hθ)
  rw [hS]
  apply le_trans (measure_mono ?_)
    (finiteClass_measure_uniformDeviation_le (D := dataLaw s) (ℓ := pointLossReal s) models
      (fun g hg z => pointLossReal_mem_Icc s hloss g z)
      (fun g hg => hmeas g (hmodels g hg)) hn hε)
  intro d hd
  obtain ⟨θ, hθ, hbad⟩ := hd
  obtain ⟨g, hg, hc⟩ := hcover θ hθ
  refine ⟨g, hg, ?_⟩
  by_contra hnot
  have hdev := abs_le.mp (le_of_not_gt hnot)
  have he := abs_le.mp (empirical_close s hn d hc)
  have hp := abs_le.mp (risk_close s (hi θ hθ) (hi g (hmodels g hg)) hc)
  have hb : |realEmpRisk s d θ - realRisk s θ| ≤ ε + 2 * ρ := by
    apply abs_le.mpr
    change -ε ≤ realEmpRisk s d g - realRisk s g ∧
      realEmpRisk s d g - realRisk s g ≤ ε at hdev
    constructor <;> linarith
  exact (not_lt_of_ge hb) hbad

/-! ## 3. Compact, Lipschitz, and Explicit Euclidean / Isometric Ball Covers -/

/-- Compact parameter sets with parameter-to-loss Lipschitz regularity admit finite uniform loss
covers at every positive scale `δ > 0`. -/
theorem compact_loss_cover [PseudoMetricSpace Θ] (s : BatchSetup X Y O Θ U n)
    (K : Set Θ) (hK : IsCompact K) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, ∀ z,
      |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ L * dist θ₁ θ₂)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ models : Finset Θ, (∀ g ∈ models, g ∈ K) ∧
      ∀ θ ∈ K, ∃ g ∈ models, ∀ z, |pointLossReal s θ z - pointLossReal s g z| ≤ L * δ := by
  classical
  obtain ⟨t, htK, ht, hcover⟩ := hK.finite_cover_balls hδ
  refine ⟨ht.toFinset, ?_, ?_⟩
  · intro g hg
    exact htK (by simpa using hg)
  · intro θ hθ
    have hm := hcover hθ
    simp only [Set.mem_iUnion] at hm
    obtain ⟨g, hg, hdist⟩ := hm
    refine ⟨g, by simpa using hg, fun z => ?_⟩
    exact (hlip θ hθ g (htK hg) z).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hdist) hL)

/-- Composition of `Architecture.LipschitzInParams` and `Objective.LipschitzInOutput` yields a
finite uniform loss cover over any compact parameter subset `K`. -/
theorem compact_loss_cover_of_lipschitz [PseudoMetricSpace Θ] [PseudoMetricSpace O]
    (s : BatchSetup X Y O Θ U n)
    {L_m L_l : ℝ≥0} (hm : Architecture.LipschitzInParams L_m s.model)
    (hl : Objective.LipschitzInOutput L_l s.loss)
    (K : Set Θ) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ models : Finset Θ, (∀ g ∈ models, g ∈ K) ∧
      ∀ θ ∈ K, ∃ g ∈ models, ∀ z,
        |pointLossReal s θ z - pointLossReal s g z| ≤ ((L_l : ℝ) * (L_m : ℝ)) * δ := by
  have hlip : ∀ θ₁ ∈ K, ∀ θ₂ ∈ K, ∀ z,
      |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ ((L_l : ℝ) * (L_m : ℝ)) * dist θ₁ θ₂ := by
    intro θ₁ _ θ₂ _ z
    have h1 := (hl.2 z.2).dist_le_mul (s.model θ₁ z.1) (s.model θ₂ z.1)
    have h2 := (hm z.1).dist_le_mul θ₁ θ₂
    rw [Real.dist_eq] at h1
    calc |pointLossReal s θ₁ z - pointLossReal s θ₂ z|
        ≤ (L_l : ℝ) * dist (s.model θ₁ z.1) (s.model θ₂ z.1) := h1
      _ ≤ (L_l : ℝ) * ((L_m : ℝ) * dist θ₁ θ₂) :=
          mul_le_mul_of_nonneg_left h2 L_l.coe_nonneg
      _ = ((L_l : ℝ) * (L_m : ℝ)) * dist θ₁ θ₂ := by ring
  exact compact_loss_cover s K hK ((L_l : ℝ) * (L_m : ℝ)) (mul_nonneg L_l.coe_nonneg L_m.coe_nonneg)
    hlip δ hδ

/-- Explicit finite loss cover on the closed Euclidean ball of radius `rad` in `Parameters d`,
directly reusing `Foundations.Geometry.euclideanBall_net`. -/
theorem euclideanBall_loss_cover {d : ℕ} (s : BatchSetup X Y O (Parameters d) U n)
    {rad δ L : ℝ} (hrad : 0 ≤ rad) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hlip : ∀ θ₁ θ₂ : Parameters d, ‖θ₁‖ ≤ rad → ‖θ₂‖ ≤ rad → ∀ z,
      |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ L * ‖θ₁ - θ₂‖) :
    ∃ models : Finset (Parameters d),
      (∀ g ∈ models, ‖g‖ ≤ rad) ∧
      models.card ≤ (max 1 ⌈2 * rad * Real.sqrt (d : ℝ) / δ⌉₊ + 1) ^ d ∧
      ∀ θ : Parameters d, ‖θ‖ ≤ rad →
        ∃ g ∈ models, ∀ z, |pointLossReal s θ z - pointLossReal s g z| ≤ L * δ := by
  obtain ⟨models, hnorm, hcard, hnet⟩ := euclideanBall_net (d := d) hrad hδ
  refine ⟨models, hnorm, hcard, fun θ hθ => ?_⟩
  obtain ⟨g, hg, hclose⟩ := hnet θ hθ
  refine ⟨g, hg, fun z => ?_⟩
  exact (hlip θ g hθ (hnorm g hg) z).trans (mul_le_mul_of_nonneg_left hclose hL)

/-- **Explicit Euclidean-ball covering uniform deviation bound** on `Parameters d` reusing
`Foundations.Geometry.euclideanBall_net`. -/
theorem euclideanBall_uniform_deviation_tail {d : ℕ} (s : BatchSetup X Y O (Parameters d) U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    {rad δ L ε : ℝ} (hrad : 0 ≤ rad) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hmeas : ∀ θ : Parameters d, ‖θ‖ ≤ rad → Measurable (pointLossReal s θ))
    (hlip : ∀ θ₁ θ₂ : Parameters d, ‖θ₁‖ ≤ rad → ‖θ₂‖ ≤ rad → ∀ z,
      |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ L * ‖θ₁ - θ₂‖)
    (hn : 1 ≤ n) (hε : 0 < ε) :
    s.sampling {dat | ∃ θ : Parameters d, ‖θ‖ ≤ rad ∧
      ε + 2 * (L * δ) < |realEmpRisk s dat θ - realRisk s θ|} ≤
      ENNReal.ofReal
        (2 * (((max 1 ⌈2 * rad * Real.sqrt (d : ℝ) / δ⌉₊ + 1) ^ d : ℕ) : ℝ) *
          Real.exp (-2 * n * ε ^ 2)) := by
  obtain ⟨models, hnorm, hcard, hcover⟩ := euclideanBall_loss_cover s hrad hδ hL hlip
  have htail := uniform_deviation_tail s hS hloss {θ : Parameters d | ‖θ‖ ≤ rad} models
    hnorm hmeas (L * δ) ε hcover hn hε
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcardR : (models.card : ℝ) ≤ ((max 1 ⌈2 * rad * Real.sqrt (d : ℝ) / δ⌉₊ + 1) ^ d : ℕ) := by
    exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * n * ε ^ 2) := (Real.exp_pos _).le
  gcongr

/-- **Isometric-ball covering uniform deviation bound**: transfers `Foundations.Geometry.BallCover`
across any surjective isometry `e : E ≃ᵢ Parameters d` (directly covering flattened neural
parameter packs `Objects.Architecture.EuclideanPack`). -/
theorem isometryEquiv_closedBall_uniform_deviation_tail {E : Type*} [PseudoMetricSpace E] {d : ℕ}
    (e : E ≃ᵢ Parameters d) (θ₀ : E) (hθ₀ : e θ₀ = 0)
    (s : BatchSetup X Y O E U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    {rad δ L ε : ℝ} (hrad : 0 ≤ rad) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hmeas : ∀ θ : E, dist θ θ₀ ≤ rad → Measurable (pointLossReal s θ))
    (hlip : ∀ θ₁ θ₂ : E, dist θ₁ θ₀ ≤ rad → dist θ₂ θ₀ ≤ rad → ∀ z,
      |pointLossReal s θ₁ z - pointLossReal s θ₂ z| ≤ L * dist θ₁ θ₂)
    (hn : 1 ≤ n) (hε : 0 < ε) :
    s.sampling {dat | ∃ θ : E, dist θ θ₀ ≤ rad ∧
      ε + 2 * (L * δ) < |realEmpRisk s dat θ - realRisk s θ|} ≤
      ENNReal.ofReal
        (2 * (((max 1 ⌈2 * rad * Real.sqrt (d : ℝ) / δ⌉₊ + 1) ^ d : ℕ) : ℝ) *
          Real.exp (-2 * n * ε ^ 2)) := by
  obtain ⟨models, hradM, hcard, hnet⟩ := isometryEquiv_closedBall_net e θ₀ hθ₀ hrad hδ
  have hcover : ∀ θ ∈ {θ : E | dist θ θ₀ ≤ rad}, ∃ g ∈ models, ∀ z,
      |pointLossReal s θ z - pointLossReal s g z| ≤ L * δ := by
    intro θ hθ
    obtain ⟨g, hg, hclose⟩ := hnet θ hθ
    exact ⟨g, hg, fun z => (hlip θ g hθ (hradM g hg) z).trans (mul_le_mul_of_nonneg_left hclose hL)⟩
  have htail := uniform_deviation_tail s hS hloss {θ : E | dist θ θ₀ ≤ rad} models
    hradM hmeas (L * δ) ε hcover hn hε
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcardR : (models.card : ℝ) ≤ ((max 1 ⌈2 * rad * Real.sqrt (d : ℝ) / δ⌉₊ + 1) ^ d : ℕ) := by
    exact_mod_cast hcard
  have hexp : 0 ≤ Real.exp (-2 * n * ε ^ 2) := (Real.exp_pos _).le
  gcongr

/-! ## 4. Approximate ERM Oracle Inequality & Finite-Class ERM Specializations -/

/-- **Approximate-ERM oracle inequality over a covered class**: any learner returning an
`η`-approximate empirical risk minimizer in `K` satisfies a quantitative excess-risk tail bound
controlled by any finite `ρ`-cover `models ⊆ K`. -/
theorem approx_learner_tail (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (K : Set Θ) (models : Finset Θ)
    (hmodels : ∀ g ∈ models, g ∈ K)
    (hmeas : ∀ θ ∈ K, Measurable (pointLossReal s θ))
    (ρ ε η : ℝ)
    (hcover : ∀ θ ∈ K, ∃ g ∈ models, ∀ z, |pointLossReal s θ z - pointLossReal s g z| ≤ ρ)
    (learner : (Fin n → X × Y) → Θ)
    (htrain : ∀ d, StatLean.StatisticalLearning.IsApproxERM K (pointLossReal s) d η (learner d))
    (hn : 1 ≤ n) (hε : 0 < ε) :
    s.sampling {d | ∃ θ ∈ K, realRisk s θ + 2 * ε + 4 * ρ + η < realRisk s (learner d)} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2)) := by
  apply le_trans (measure_mono ?_)
    (uniform_deviation_tail s hS hloss K models hmodels hmeas ρ ε hcover hn hε)
  intro d hd
  obtain ⟨θ, hθ, hbad⟩ := hd
  by_contra hnone
  have hdev : ∀ g ∈ K, |realEmpRisk s d g - realRisk s g| ≤ ε + 2 * ρ := by
    simpa only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] using hnone
  have ha := abs_le.mp (hdev (learner d) (htrain d).1)
  have hb := abs_le.mp (hdev θ hθ)
  have ho := (htrain d).2 θ hθ
  change realEmpRisk s d (learner d) ≤ realEmpRisk s d θ + η at ho
  linarith

/-- **Finite-class approximate-ERM oracle inequality** (specializing `approx_learner_tail` to
`K = ↑models` and `ρ = 0`, absorbing legacy `FiniteLearning.approx_select_tail`). -/
theorem approx_select_tail (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (models : Finset Θ)
    (hmeas : ∀ θ ∈ models, Measurable (pointLossReal s θ))
    (learner : (Fin n → X × Y) → Θ) (η ε : ℝ)
    (htrain : ∀ d, StatLean.StatisticalLearning.IsApproxERM (↑models : Set Θ)
      (pointLossReal s) d η (learner d))
    (hn : 1 ≤ n) (hε : 0 < ε) :
    s.sampling {d | ∃ θ ∈ models, realRisk s θ + 2 * ε + η < realRisk s (learner d)} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2)) := by
  have hcov : ∀ θ ∈ (↑models : Set Θ), ∃ g ∈ models, ∀ z,
      |pointLossReal s θ z - pointLossReal s g z| ≤ 0 := fun θ hθ =>
    ⟨θ, hθ, fun z => by simp⟩
  have h := approx_learner_tail s hS hloss (↑models : Set Θ) models (fun _ hg => hg)
    (fun θ hθ => hmeas θ hθ) 0 ε η hcov learner htrain hn hε
  simpa only [mul_zero, add_zero, Finset.mem_coe] using h

/-- **Finite-class exact-ERM oracle inequality** (specializing `approx_select_tail` to
`ermSelect` with `η = 0`, absorbing legacy `FiniteLearning.select_tail`). -/
theorem select_tail (s : BatchSetup X Y O Θ U n) [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (models : Finset Θ) (hne : models.Nonempty)
    (hmeas : ∀ θ ∈ models, Measurable (pointLossReal s θ))
    (ε : ℝ) (hn : 1 ≤ n) (hε : 0 < ε) :
    s.sampling {d | ∃ θ ∈ models,
      realRisk s θ + 2 * ε < realRisk s (ermSelect s models hne d)} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2)) := by
  have htrain : ∀ d : Fin n → X × Y, StatLean.StatisticalLearning.IsApproxERM (↑models : Set Θ)
      (pointLossReal s) d 0 (ermSelect s models hne d) := fun d => by
    simpa [StatLean.StatisticalLearning.IsApproxERM, StatLean.StatisticalLearning.IsERM] using
      ermSelect_isERM s models hne d
  simpa only [add_zero] using
    approx_select_tail s hS hloss models hmeas (ermSelect s models hne) 0 ε htrain hn hε

end SetupHelpers

/-! ## 5. First-Class `TheoremFamily` Exports & Kernel-Checked `Dominates` Over Finite-Class ERM -/

section TheoremFamiliesAndDominance

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- Base region for IID bounded-`[0, 1]` covering and ERM bounds on `BatchSetup`. -/
def coveringBaseRegion : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.Bounded01 s.loss}

/-- Sub-region of `coveringBaseRegion` where every hypothesis in `models` has measurable loss. -/
def finiteClassRegion (models : Finset Θ) : BatchRegion X Y O Θ U n :=
  {s | s ∈ coveringBaseRegion ∧ ∀ θ ∈ models, Measurable (pointLossReal s θ)}

/-- Sub-region of `finiteClassRegion models` where `learner` is an `η`-approximate ERM. -/
def finiteApproxERMRegion (models : Finset Θ) (η : ℝ) (learner : (Fin n → X × Y) → Θ) :
    BatchRegion X Y O Θ U n :=
  {s | s ∈ finiteClassRegion models ∧
       ∀ d, StatLean.StatisticalLearning.IsApproxERM (↑models : Set Θ)
         (pointLossReal s) d η (learner d)}

private def coveringGenSig : GuaranteeSignature :=
  { observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper }

private def coveringRiskSig : GuaranteeSignature :=
  { observable := .populationRisk
    operator := .valueBound
    quantifier := .highProb
    modality := .upper }

/-- Covering uniform-deviation `TheoremFamily` on `coveringBaseRegion`. -/
def coveringUniformDeviationFamily (hn : 1 ≤ n) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := coveringBaseRegion
  conclusion := fun s =>
    ∀ (K : Set Θ) (models : Finset Θ) (ρ ε : ℝ),
      (∀ g ∈ models, g ∈ K) →
      (∀ θ ∈ K, Measurable (pointLossReal s θ)) →
      (∀ θ ∈ K, ∃ g ∈ models, ∀ z, |pointLossReal s θ z - pointLossReal s g z| ≤ ρ) →
      0 < ε →
      s.sampling {d | ∃ θ ∈ K, ε + 2 * ρ < |realEmpRisk s d θ - realRisk s θ|} ≤
        ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  family := .generalization
  signature := coveringGenSig
  proved := fun s ⟨hprob, hS, hloss⟩ K models ρ ε hmodels hmeas hcover hε =>
    @uniform_deviation_tail X Y O Θ U _ _ _ n s hprob hS hloss K models hmodels hmeas ρ ε hcover
      hn hε

/-- Covering approximate-ERM oracle-inequality `TheoremFamily` on `coveringBaseRegion`. -/
def coveringApproxLearnerFamily (hn : 1 ≤ n) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := coveringBaseRegion
  conclusion := fun s =>
    ∀ (K : Set Θ) (models : Finset Θ) (ρ ε η : ℝ) (learner : (Fin n → X × Y) → Θ),
      (∀ g ∈ models, g ∈ K) →
      (∀ θ ∈ K, Measurable (pointLossReal s θ)) →
      (∀ θ ∈ K, ∃ g ∈ models, ∀ z, |pointLossReal s θ z - pointLossReal s g z| ≤ ρ) →
      (∀ d, StatLean.StatisticalLearning.IsApproxERM K (pointLossReal s) d η (learner d)) →
      0 < ε →
      s.sampling {d | ∃ θ ∈ K, realRisk s θ + 2 * ε + 4 * ρ + η < realRisk s (learner d)} ≤
        ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  family := .generalization
  signature := coveringRiskSig
  proved := fun s ⟨hprob, hS, hloss⟩ K models ρ ε η learner hmodels hmeas hcover htrain hε =>
    @approx_learner_tail X Y O Θ U _ _ _ n s hprob hS hloss K models hmodels hmeas ρ ε η hcover
      learner htrain hn hε

/-- Finite-class uniform-deviation `TheoremFamily`. -/
def finiteClassUniformDeviationFamily (models : Finset Θ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finiteClassRegion models
  conclusion := fun s =>
    s.sampling {d | ∃ θ ∈ models, ε < |realEmpRisk s d θ - realRisk s θ|} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  family := .generalization
  signature := coveringGenSig
  proved := fun s ⟨⟨hprob, hS, hloss⟩, hmeas⟩ => by
    have hcov : ∀ θ ∈ (↑models : Set Θ), ∃ g ∈ models, ∀ z,
        |pointLossReal s θ z - pointLossReal s g z| ≤ 0 := fun θ hθ =>
      ⟨θ, hθ, fun z => by simp⟩
    have h := @uniform_deviation_tail X Y O Θ U _ _ _ n s hprob hS hloss (↑models : Set Θ) models
      (fun _ hg => hg) (fun θ hθ => hmeas θ hθ) 0 ε hcov hn hε
    simpa only [mul_zero, add_zero, Finset.mem_coe] using h

/-- Finite-class approximate-ERM `TheoremFamily` (absorbing `FiniteLearning.approx_select_tail`). -/
def finiteApproxSelectFamily (models : Finset Θ) (hn : 1 ≤ n) (η : ℝ) {ε : ℝ} (hε : 0 < ε)
    (learner : (Fin n → X × Y) → Θ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finiteApproxERMRegion models η learner
  conclusion := fun s =>
    s.sampling {d | ∃ θ ∈ models, realRisk s θ + 2 * ε + η < realRisk s (learner d)} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  family := .generalization
  signature := coveringRiskSig
  proved := fun s ⟨⟨⟨hprob, hS, hloss⟩, hmeas⟩, htrain⟩ =>
    @approx_select_tail X Y O Θ U _ _ _ n s hprob hS hloss models hmeas learner η ε htrain hn hε

/-- Finite-class exact-ERM `TheoremFamily` using `ermSelect` (absorbing `FiniteLearning.select_tail`). -/
def finiteExactSelectFamily (models : Finset Θ) (hne : models.Nonempty) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := finiteClassRegion models
  conclusion := fun s =>
    s.sampling {d | ∃ θ ∈ models,
      realRisk s θ + 2 * ε < realRisk s (ermSelect s models hne d)} ≤
      ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  family := .generalization
  signature := coveringRiskSig
  proved := fun s ⟨⟨hprob, hS, hloss⟩, hmeas⟩ =>
    @select_tail X Y O Θ U _ _ _ n s hprob hS hloss models hne hmeas ε hn hε

/-- **Kernel-checked dominance**: covering uniform deviation entails the covering approximate-ERM
oracle inequality on the exact same `coveringBaseRegion`. -/
theorem coveringUniformDeviation_dominates_coveringApproxLearner (hn : 1 ≤ n) :
    Dominates
      (coveringUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn).toClaimSpec
      (coveringApproxLearnerFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn).toClaimSpec := by
  refine ⟨Set.Subset.rfl,
    fun s _ hud K models ρ ε η learner hmodels hmeas hcover htrain hε => ?_⟩
  refine (measure_mono ?_).trans (hud K models ρ ε hmodels hmeas hcover hε)
  intro d hd
  obtain ⟨θ, hθ, hbad⟩ := hd
  by_contra hnone
  have hdev : ∀ g ∈ K, |realEmpRisk s d g - realRisk s g| ≤ ε + 2 * ρ := by
    simpa only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] using hnone
  have ha := abs_le.mp (hdev (learner d) (htrain d).1)
  have hb := abs_le.mp (hdev θ hθ)
  have ho := (htrain d).2 θ hθ
  change realEmpRisk s d (learner d) ≤ realEmpRisk s d θ + η at ho
  linarith

/-- **Kernel-checked dominance**: covering uniform deviation dominates finite-class uniform
deviation (`K = ↑models, ρ = 0`). -/
theorem coveringUniformDeviation_dominates_finiteClassUniformDeviation
    (models : Finset Θ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Dominates
      (coveringUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn).toClaimSpec
      (finiteClassUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U)
        models hn hε).toClaimSpec := by
  refine ⟨fun _ hs => hs.1, fun s ⟨_, hmeas⟩ hud => ?_⟩
  have hcov : ∀ θ ∈ (↑models : Set Θ), ∃ g ∈ models, ∀ z,
      |pointLossReal s θ z - pointLossReal s g z| ≤ 0 := fun θ hθ => ⟨θ, hθ, fun z => by simp⟩
  have h := hud (↑models : Set Θ) models 0 ε (fun _ hg => hg) (fun θ hθ => hmeas θ hθ) hcov hε
  change s.sampling {d | ∃ θ ∈ models, ε < |realEmpRisk s d θ - realRisk s θ|} ≤
    ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  simpa only [mul_zero, add_zero, Finset.mem_coe] using h

/-- **Kernel-checked dominance**: covering approximate-ERM dominates finite-class approximate-ERM. -/
theorem coveringApproxLearner_dominates_finiteApproxSelect
    (models : Finset Θ) (hn : 1 ≤ n) (η : ℝ) {ε : ℝ} (hε : 0 < ε)
    (learner : (Fin n → X × Y) → Θ) :
    Dominates
      (coveringApproxLearnerFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn).toClaimSpec
      (finiteApproxSelectFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U)
        models hn η hε learner).toClaimSpec := by
  refine ⟨fun _ hs => hs.1.1, fun s ⟨⟨_, hmeas⟩, htrain⟩ hcov_erm => ?_⟩
  have hcov : ∀ θ ∈ (↑models : Set Θ), ∃ g ∈ models, ∀ z,
      |pointLossReal s θ z - pointLossReal s g z| ≤ 0 := fun θ hθ => ⟨θ, hθ, fun z => by simp⟩
  have h := hcov_erm (↑models : Set Θ) models 0 ε η learner (fun _ hg => hg)
    (fun θ hθ => hmeas θ hθ) hcov htrain hε
  change s.sampling {d | ∃ θ ∈ models, realRisk s θ + 2 * ε + η < realRisk s (learner d)} ≤
    ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  simpa only [mul_zero, add_zero, Finset.mem_coe] using h

/-- **Kernel-checked dominance**: covering approximate-ERM dominates finite-class exact ERM
(`ermSelect`). -/
theorem coveringApproxLearner_dominates_finiteExactSelect
    (models : Finset Θ) (hne : models.Nonempty) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Dominates
      (coveringApproxLearnerFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn).toClaimSpec
      (finiteExactSelectFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U)
        models hne hn hε).toClaimSpec := by
  refine ⟨fun _ hs => hs.1, fun s ⟨_, hmeas⟩ hcov_erm => ?_⟩
  have hcov : ∀ θ ∈ (↑models : Set Θ), ∃ g ∈ models, ∀ z,
      |pointLossReal s θ z - pointLossReal s g z| ≤ 0 := fun θ hθ => ⟨θ, hθ, fun z => by simp⟩
  have htrain : ∀ d : Fin n → X × Y, StatLean.StatisticalLearning.IsApproxERM (↑models : Set Θ)
      (pointLossReal s) d 0 (ermSelect s models hne d) := fun d => by
    simpa [StatLean.StatisticalLearning.IsApproxERM, StatLean.StatisticalLearning.IsERM] using
      ermSelect_isERM s models hne d
  have h := hcov_erm (↑models : Set Θ) models 0 ε 0 (ermSelect s models hne) (fun _ hg => hg)
    (fun θ hθ => hmeas θ hθ) hcov htrain hε
  change s.sampling {d | ∃ θ ∈ models,
      realRisk s θ + 2 * ε < realRisk s (ermSelect s models hne d)} ≤
    ENNReal.ofReal (2 * models.card * Real.exp (-2 * n * ε ^ 2))
  simpa only [mul_zero, add_zero, Finset.mem_coe] using h

/-- **Kernel-checked transitive dominance**: covering uniform deviation dominates finite-class exact
ERM (`ermSelect`). -/
theorem coveringUniformDeviation_dominates_finiteExactSelect
    (models : Finset Θ) (hne : models.Nonempty) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Dominates
      (coveringUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn).toClaimSpec
      (finiteExactSelectFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U)
        models hne hn hε).toClaimSpec :=
  (coveringUniformDeviation_dominates_coveringApproxLearner hn).trans
    (coveringApproxLearner_dominates_finiteExactSelect models hne hn hε)

end TheoremFamiliesAndDominance

end OpenTheory.Theorems.Generalization.Covering
