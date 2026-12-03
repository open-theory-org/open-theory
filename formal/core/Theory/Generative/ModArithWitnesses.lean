import Assumptions.Generative.WellPosed
import Assumptions.Generative.Guarded
import Assumptions.Generative.Contexts
import Assumptions.Instances.RelabelledModularAddition
import Assumptions.Instances.FoldedModularAddition
import Theory.Generative.RelabelledModAdd
import Theory.Generative.RelabelledModAddSampling
import Theory.Generative.RelabelledModAddNeural
import Theory.Generative.FoldedModAdd
import Theory.Generative.ModArithArchitectures
import Theory.Generative.Witnesses
import Theory.Generative.Countermodels
import Theory.Training.Singular.AnalyticRLCT
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Exact-Threshold Non-Vacuity Witnesses & Drop-One Countermodels for Modular Arithmetic & SLT

Provides kernel-checked non-vacuity witnesses and drop-one countermodels closing all downgraded
threshold witnesses in `CertifyGraph.lean` and certifying `proved_subset_minimal = true` across
Task 1 (`RelabelledModularAddition`), Task 2 (`FoldedModularAddition`), Singular Learning Theory
(`AnalyticRLCT.exists_isRLCT`), and all three neural architecture families (`QuadMLP`,
`DeepReLUMLP`, `OneLayerAttention`, `DepthLTransformer`, `SelectiveSSM`, `LTISSM`):

1. **Exact-threshold witnesses closing `CertifyGraph.lean` downgrades:**
   * `witness_relabelModAdd_p17`: concrete `ZMod 17` witness (`p = 17`, `n = 1`, `π = 1`)
     satisfying every premise of `relabel_recovery_lower_bound_missing_symbol` and
     `iid_recovery_lower_bound_missing_symbol`, including `1 ≤ (17 / 24) * log 16`.
   * `witness_relabelModAdd_naive_vacuous`: concrete `ZMod (2 * 3 ^ 14)` full-table witness
     (`p = 2 * 3 ^ 14`, `n = p * p`, `π = 1`) satisfying every premise of
     `naive_union_bound_vacuous_full_table`.
   * `witness_singular_analytic_rlct`: concrete real-analytic witness `K(x) = (x 0)^2` and
     compactly supported prior `φ(x) = max (1 - ‖x‖) 0` on `U = ⊤ ⊆ EuclideanSpace ℝ (Fin 1)`
     satisfying every exact hypothesis of `OpenTheory.Singular.exists_isRLCT`.
2. **Task-2 prime-pair and cross-architecture non-vacuity witnesses:**
   * `witness_foldedModAdd_5_2`, `witness_foldedModAdd_7_3`, `witness_foldedModAdd_17_3`:
     concrete prime pairs `(p, q) ∈ {(5, 2), (7, 3), (17, 3)}` witnessing `Nat.Prime p`,
     `Nat.Prime q`, `q < p`, `WellPosedSetting (foldedModAddSetting p q 1 1 1)`,
     `GuardedWithoutReplacement`, `GuardedContaminated` (`ε = 1/100`), `GuardedSelectionBiased`
     (`sel = fun _ => 1`), and `Sampling.IID`.
   * `witness_modArith_all_architectures`: concrete witness instantiating `QuadMLP`,
     `DeepReLUMLP`, `OneLayerAttention`, `DepthLTransformer`, `SelectiveSSM`, and `LTISSM` on
     both Task 1 (`p = 5`) and Task 2 (`p = 5, q = 2`) with exact zero classification error and
     positive finite `CostVector`.
3. **Drop-one countermodels certifying minimality:**
   * `countermodel_task2_drop_q_lt_p`: dropping `q < p` (`p = 3, q = 5`, both prime) makes
     `foldMod 3 5` injective and refutes `foldedModAdd_not_left_cancel`.
   * `countermodel_task2_drop_coprime`: dropping `¬ (q ∣ p)` (`p = 6, q = 3`, with `3 < 6`) makes
     `foldMod 6 3` and `foldedModAdd 6 3` additive homomorphisms and destroys `foldMod_aperiodic`
     via the explicit nonzero period `d = 3 ≠ 0` in `ZMod 6`.
   * `countermodel_task1_drop_oneHot`: dropping one-hot encoding in favor of `valEncoding` on
     `ZMod 3` breaks `π`-metric invariance (wrapping `valEncoding_perm_distorts_metric`).
   * `countermodel_task1_drop_withoutReplacement_le_card`: dropping `n ≤ Fintype.card X`
     (`X = Bool, n = 3 > 2`) collapses raw `Sampling.WithoutReplacement` to the zero measure
     (`S Set.univ = 0`, not a probability measure).
   * `countermodel_task1_drop_contamination_small`: dropping the small-contamination bound
     (`p = 7, ε = 6 / 7 ≤ 1`) makes two distinct Task-1 targets induce identical contaminated
     laws (`tvDist = 0`), refuting exact recovery for every estimator.
   * `countermodel_arch_drop_width_ge_p`: dropping `p ≤ m` (`p = 3, m = 2`) proves no width-2
     linear-readout architecture (`QuadMLP 3 2`, `SelectiveSSM 3 2`, or any width-2 linear head)
     can realize exact scaled one-hot indicator logits for `relabelTarget (p := 3) 1`.

Zero `sorry`, zero `native_decide`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Classical ENNReal

namespace OpenTheory.Generative.ModArithWitnesses

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative
open OpenTheory.Generative.RelabelledModAdd
open OpenTheory.Generative.RelabelledModAddSampling
open OpenTheory.Generative.RelabelledModAddNeural
open OpenTheory.Generative.FoldedModAdd
open OpenTheory.Generative.ModArithArchitectures
open OpenTheory.Probability

/-! ## Section 1: Exact-Threshold Witnesses Closing `CertifyGraph.lean` Downgrades -/

/-- Exact real-analytic inequality `1 ≤ (17 / 24) * log 16` backing `witness_relabelModAdd_p17`. -/
private theorem one_le_seventeen_div_24_mul_log_16 :
    (1 : ℝ) ≤ (17 : ℝ) / 24 * Real.log ((17 - 1 : ℕ) : ℝ) := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (16 : ℝ) := by
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 2 := pow_lt_pow_left₀ he3 (Real.exp_nonneg 1) (by norm_num)
      _ < 16 := by norm_num
  have hlog2 : (2 : ℝ) < Real.log (16 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 2) hexp2
    rwa [Real.log_exp] at h
  have hcast : ((17 - 1 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [hcast]
  linarith

/-- **Exact-threshold witness for `p = 17` (`relabel_recovery_lower_bound_missing_symbol` &
`iid_recovery_lower_bound_missing_symbol`):** exhibits concrete `ZMod 17`, `π = 1`, `n = 1`, and
the guarded without-replacement dataset law `S`, proving `Nat.Prime 17`, `17 ≤ 17`, `1 ≤ n ≤ 17²`,
`GuardedWithoutReplacement`, `Sampling.WithoutReplacement`, and both threshold inequalities
`n ≤ (17 / 24) * log 16` and `n ≤ (17 / 12) * log 16`. -/
theorem witness_relabelModAdd_p17 :
    ∃ (π : Equiv.Perm (ZMod 17)) (n : ℕ)
      (S : Measure (Fin n → (ZMod 17 × ZMod 17) × ZMod 17)),
      Nat.Prime 17 ∧
      17 ≤ 17 ∧
      1 ≤ n ∧
      n ≤ 17 * 17 ∧
      GuardedWithoutReplacement (relabelTask (p := 17) π) S ∧
      Sampling.WithoutReplacement (relabelTask (p := 17) π) S ∧
      (n : ℝ) ≤ (17 : ℝ) / 24 * Real.log ((17 - 1 : ℕ) : ℝ) ∧
      (n : ℝ) ≤ (17 : ℝ) / 12 * Real.log ((17 - 1 : ℕ) : ℝ) := by
  let π : Equiv.Perm (ZMod 17) := 1
  let S : Measure (Fin 1 → (ZMod 17 × ZMod 17) × ZMod 17) :=
    (uniformOn {x : Fin 1 → ZMod 17 × ZMod 17 | Function.Injective x}).bind
      (Sampling.labelled (relabelTask (p := 17) π))
  have hprime17 : Nat.Prime 17 := by decide
  have hcard17 : (1 : ℕ) ≤ Fintype.card (ZMod 17 × ZMod 17) := by
    rw [Fintype.card_prod, ZMod.card]
    omega
  have hguard : GuardedWithoutReplacement (relabelTask (p := 17) π) S :=
    ⟨rfl, le_rfl, hcard17⟩
  have hlog24 : ((1 : ℕ) : ℝ) ≤ (17 : ℝ) / 24 * Real.log ((17 - 1 : ℕ) : ℝ) := by
    simpa using one_le_seventeen_div_24_mul_log_16
  have hlog12 : ((1 : ℕ) : ℝ) ≤ (17 : ℝ) / 12 * Real.log ((17 - 1 : ℕ) : ℝ) := by
    have hlog_nn : 0 ≤ Real.log ((17 - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by norm_num)
    linarith
  exact ⟨π, 1, S, hprime17, le_rfl, le_rfl, by decide, hguard, rfl, hlog24, hlog12⟩

/-- **Exact-threshold witness for `p = 2 * 3 ^ 14` (`naive_union_bound_vacuous_full_table`):**
exhibits concrete `ZMod (2 * 3 ^ 14)`, `π = 1`, and the full-table (`n = p * p`) guarded
without-replacement dataset law `S`, proving `NeZero (2 * 3 ^ 14)`, `2 * 3 ^ 14 ≤ 2 * 3 ^ 14`,
`GuardedWithoutReplacement`, `Sampling.WithoutReplacement`, and the full-table vacuity bound
`1 ≤ |H_p| * exp(- p² * (6 / p))`. -/
theorem witness_relabelModAdd_naive_vacuous :
    ∃ (π : Equiv.Perm (ZMod (2 * 3 ^ 14)))
      (S : Measure
        (Fin ((2 * 3 ^ 14) * (2 * 3 ^ 14)) →
          (ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14)) × ZMod (2 * 3 ^ 14))),
      NeZero (2 * 3 ^ 14) ∧
      2 * 3 ^ 14 ≤ 2 * 3 ^ 14 ∧
      GuardedWithoutReplacement (relabelTask (p := 2 * 3 ^ 14) π) S ∧
      Sampling.WithoutReplacement (relabelTask (p := 2 * 3 ^ 14) π) S ∧
      1 ≤ (Nat.card (hypothesisClass (2 * 3 ^ 14)) : ℝ) *
        Real.exp (-(((2 * 3 ^ 14) * (2 * 3 ^ 14) : ℕ) : ℝ) *
          (6 / ((2 * 3 ^ 14 : ℕ) : ℝ))) := by
  have hnz : NeZero (2 * 3 ^ 14) := inferInstance
  let π : Equiv.Perm (ZMod (2 * 3 ^ 14)) := 1
  let n : ℕ := (2 * 3 ^ 14) * (2 * 3 ^ 14)
  let S : Measure (Fin n → (ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14)) × ZMod (2 * 3 ^ 14)) :=
    (uniformOn {x : Fin n → ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14) | Function.Injective x}).bind
      (Sampling.labelled (relabelTask (p := 2 * 3 ^ 14) π))
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    norm_num
  have hle_card : n ≤ Fintype.card (ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14)) := by
    rw [Fintype.card_prod, ZMod.card]
  have hguard : GuardedWithoutReplacement (relabelTask (p := 2 * 3 ^ 14) π) S :=
    ⟨rfl, hn1, hle_card⟩
  have hvac := naive_union_bound_vacuous_full_table (p := 2 * 3 ^ 14) le_rfl
  exact ⟨π, S, hnz, le_rfl, hguard, rfl, hvac⟩

/-- **Exact real-analytic SLT witness (`OpenTheory.Singular.exists_isRLCT`):**
exhibits `U = ⊤ : Opens (EuclideanSpace ℝ (Fin 1))`, quadratic real-analytic loss
`K(x) = (x 0) ^ 2`, and continuous compactly supported hat prior `φ(x) = max (1 - ‖x‖) 0`,
satisfying every hypothesis of `OpenTheory.Singular.exists_isRLCT` verbatim. -/
theorem witness_singular_analytic_rlct :
    ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))
      (K φ : EuclideanSpace ℝ (Fin 1) → ℝ),
      AnalyticOnNhd ℝ K U ∧
      (∀ x ∈ U, ∃ᶠ y in 𝓝 x, K y ≠ 0) ∧
      (∀ x ∈ U, 0 ≤ K x) ∧
      Continuous φ ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ (U : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ x ∈ tsupport φ, K x = 0 → 0 < φ x) ∧
      (∃ x ∈ tsupport φ, K x = 0) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊤
  let K : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (x 0) ^ 2
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => max (1 - ‖x‖) 0
  have hK : AnalyticOnNhd ℝ K U := by
    intro x _
    have hproj : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) => z 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).analyticAt x
    exact hproj.pow 2
  have hK0 : ∀ x ∈ U, ∃ᶠ y in 𝓝 x, K y ≠ 0 := by
    intro x _
    rw [Metric.nhds_basis_ball.frequently_iff]
    intro r hr
    by_cases hx0 : x 0 = 0
    · let y : EuclideanSpace ℝ (Fin 1) := x + EuclideanSpace.single (0 : Fin 1) (r / 2)
      have hy0 : y 0 = r / 2 := by
        simp [y, hx0, EuclideanSpace.single]
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hr, Fin.sum_univ_one,
          hy0, hx0, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
        nlinarith
      · dsimp only [K]
        rw [hy0]
        exact pow_ne_zero 2 (half_pos hr).ne'
    · refine ⟨x, Metric.mem_ball_self hr, ?_⟩
      exact pow_ne_zero 2 hx0
  have hKnn : ∀ x ∈ U, 0 ≤ K x := fun x _ => sq_nonneg (x 0)
  have hφ : Continuous φ := (continuous_const.sub continuous_norm).max continuous_const
  have hsupp_sub : Function.support φ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    apply hx
    exact max_eq_right (by linarith)
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hsupp_sub
  have hφU : tsupport φ ⊆ (U : Set (EuclideanSpace ℝ (Fin 1))) := Set.subset_univ _
  have hpos : ∀ x ∈ tsupport φ, K x = 0 → 0 < φ x := by
    intro x _ hKx
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp hKx
    have hx_eq : x = 0 := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi, hx0]
      rfl
    rw [hx_eq]
    dsimp only [φ]
    rw [norm_zero]
    norm_num
  have hzero : ∃ x ∈ tsupport φ, K x = 0 := by
    refine ⟨0, subset_tsupport φ ?_, ?_⟩
    · rw [Function.mem_support]
      dsimp only [φ]
      rw [norm_zero]
      norm_num
    · dsimp only [K]
      simp
  exact ⟨U, K, φ, hK, hK0, hKnn, hφ, hφc, hφU, hpos, hzero⟩

/-- Direct kernel check confirming `OpenTheory.Singular.exists_isRLCT` applies to the exact
witness constructed in `witness_singular_analytic_rlct`. -/
theorem witness_singular_analytic_rlct_applies :
    ∃ (K φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lam : ℚ),
      0 < lam ∧ OpenTheory.Singular.IsRLCT K φ volume lam := by
  obtain ⟨U, K, φ, hK, hK0, hKnn, hφ, hφc, hφU, hpos, hzero⟩ := witness_singular_analytic_rlct
  obtain ⟨lam, hlam, hrlct⟩ :=
    OpenTheory.Singular.exists_isRLCT U hK hK0 hKnn hφ hφc hφU hpos hzero
  exact ⟨K, φ, lam, hlam, hrlct⟩

/-! ## Section 2: Concrete Non-Vacuity Witnesses for Task 2 (`FoldedModularAddition`) & Architectures -/

/-- Generic prime-pair witness builder for Task 2 (`FoldedModularAddition`) across all 4 sampling
regimes: `GuardedWithoutReplacement`, `GuardedContaminated` (`ε = 1 / 100`),
`GuardedSelectionBiased` (`sel = fun _ => 1`), and `Sampling.IID`. -/
private theorem witness_foldedModAdd_of_prime_lt (p q : ℕ) [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    ∃ (Q : Measure ((ZMod p × ZMod p) × ZMod q))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q)),
      Nat.Prime p ∧
      Nat.Prime q ∧
      q < p ∧
      WellPosedSetting (foldedModAddSetting p q 1 1 1) ∧
      GuardedWithoutReplacement (relabelFoldedTask (p := p) (q := q) 1 1)
        (foldedModAddSetting p q 1 1 1).sampling ∧
      GuardedContaminated (foldedModAddSetting p q 1 1 1).law Q (1 / 100 : ℝ≥0∞) S_cont ∧
      GuardedSelectionBiased (foldedModAddSetting p q 1 1 1).law (fun _ => 1) S_sel ∧
      Sampling.IID (foldedModAddSetting p q 1 1 1).law S_iid := by
  let s := foldedModAddSetting p q 1 1 1
  have h1lepp : 1 ≤ p * p := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hwp : WellPosedSetting s := foldedModAddSetting_wellPosed p q 1 1 le_rfl h1lepp
  have hwor : GuardedWithoutReplacement (relabelFoldedTask (p := p) (q := q) 1 1) s.sampling :=
    foldedModAddSetting_guardedWithoutReplacement p q 1 1 le_rfl h1lepp
  have hlaw_prob : IsProbabilityMeasure s.law := hwp.isProbabilityMeasure_law
  let Q : Measure ((ZMod p × ZMod p) × ZMod q) := Measure.dirac ((0, 0), 0)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have heps : (1 / 100 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  let S_cont : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q) :=
    StatLean.StatisticalLearning.sampleLaw ((1 - (1 / 100 : ℝ≥0∞)) • s.law + (1 / 100 : ℝ≥0∞) • Q) 1
  have hcont : GuardedContaminated s.law Q (1 / 100 : ℝ≥0∞) S_cont :=
    ⟨rfl, hlaw_prob, hQ_prob, heps⟩
  let S_sel : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ _z, (1 : ℝ≥0∞) ∂s.law)⁻¹ • s.law.withDensity (fun _ => 1)) 1
  have hint1 : ∫⁻ _z, (1 : ℝ≥0∞) ∂s.law = 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  have hsel : GuardedSelectionBiased s.law (fun _ => 1) S_sel :=
    ⟨rfl, by rw [hint1]; exact one_ne_zero, by rw [hint1]; exact ENNReal.one_ne_top⟩
  let S_iid : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q) :=
    StatLean.StatisticalLearning.sampleLaw s.law 1
  have hiid : Sampling.IID s.law S_iid := rfl
  exact ⟨Q, S_cont, S_sel, S_iid, hp, hq, hqp, hwp, hwor, hcont, hsel, hiid⟩

/-- **Concrete Task-2 non-vacuity witness for `(p, q) = (5, 2)`:** certifies `Nat.Prime 5`,
`Nat.Prime 2`, `2 < 5`, jointly-measurable `WellPosedSetting (foldedModAddSetting 5 2 1 1 1)`,
`GuardedWithoutReplacement`, `GuardedContaminated` (`ε = 1 / 100`), `GuardedSelectionBiased`
(`sel = fun _ => 1`), and `Sampling.IID`. -/
theorem witness_foldedModAdd_5_2 :
    ∃ (Q : Measure ((ZMod 5 × ZMod 5) × ZMod 2))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      2 < 5 ∧
      WellPosedSetting (foldedModAddSetting 5 2 1 1 1) ∧
      GuardedWithoutReplacement (relabelFoldedTask (p := 5) (q := 2) 1 1)
        (foldedModAddSetting 5 2 1 1 1).sampling ∧
      GuardedContaminated (foldedModAddSetting 5 2 1 1 1).law Q (1 / 100 : ℝ≥0∞) S_cont ∧
      GuardedSelectionBiased (foldedModAddSetting 5 2 1 1 1).law (fun _ => 1) S_sel ∧
      Sampling.IID (foldedModAddSetting 5 2 1 1 1).law S_iid := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 2 := by decide
  have hqp : 2 < 5 := by omega
  obtain ⟨Q, S_cont, S_sel, S_iid, hp', hq', hqp', hwp, hwor, hcont, hsel, hiid⟩ :=
    witness_foldedModAdd_of_prime_lt 5 2 hp hq hqp
  exact ⟨Q, S_cont, S_sel, S_iid, hp', hq', hqp', hwp, hwor, hcont, hsel, hiid⟩

/-- **Concrete Task-2 non-vacuity witness for `(p, q) = (7, 3)`:** certifies `Nat.Prime 7`,
`Nat.Prime 3`, `3 < 7`, jointly-measurable `WellPosedSetting (foldedModAddSetting 7 3 1 1 1)`,
`GuardedWithoutReplacement`, `GuardedContaminated` (`ε = 1 / 100`), `GuardedSelectionBiased`
(`sel = fun _ => 1`), and `Sampling.IID`. -/
theorem witness_foldedModAdd_7_3 :
    ∃ (Q : Measure ((ZMod 7 × ZMod 7) × ZMod 3))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod 7 × ZMod 7) × ZMod 3)),
      Nat.Prime 7 ∧
      Nat.Prime 3 ∧
      3 < 7 ∧
      WellPosedSetting (foldedModAddSetting 7 3 1 1 1) ∧
      GuardedWithoutReplacement (relabelFoldedTask (p := 7) (q := 3) 1 1)
        (foldedModAddSetting 7 3 1 1 1).sampling ∧
      GuardedContaminated (foldedModAddSetting 7 3 1 1 1).law Q (1 / 100 : ℝ≥0∞) S_cont ∧
      GuardedSelectionBiased (foldedModAddSetting 7 3 1 1 1).law (fun _ => 1) S_sel ∧
      Sampling.IID (foldedModAddSetting 7 3 1 1 1).law S_iid := by
  have hp : Nat.Prime 7 := by decide
  have hq : Nat.Prime 3 := by decide
  have hqp : 3 < 7 := by omega
  obtain ⟨Q, S_cont, S_sel, S_iid, hp', hq', hqp', hwp, hwor, hcont, hsel, hiid⟩ :=
    witness_foldedModAdd_of_prime_lt 7 3 hp hq hqp
  exact ⟨Q, S_cont, S_sel, S_iid, hp', hq', hqp', hwp, hwor, hcont, hsel, hiid⟩

/-- **Concrete Task-2 non-vacuity witness for `(p, q) = (17, 3)`:** certifies `Nat.Prime 17`,
`Nat.Prime 3`, `3 < 17`, jointly-measurable `WellPosedSetting (foldedModAddSetting 17 3 1 1 1)`,
`GuardedWithoutReplacement`, `GuardedContaminated` (`ε = 1 / 100`), `GuardedSelectionBiased`
(`sel = fun _ => 1`), and `Sampling.IID` (also satisfying the `17 ≤ p` asymptotic threshold). -/
theorem witness_foldedModAdd_17_3 :
    ∃ (Q : Measure ((ZMod 17 × ZMod 17) × ZMod 3))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod 17 × ZMod 17) × ZMod 3)),
      Nat.Prime 17 ∧
      Nat.Prime 3 ∧
      3 < 17 ∧
      WellPosedSetting (foldedModAddSetting 17 3 1 1 1) ∧
      GuardedWithoutReplacement (relabelFoldedTask (p := 17) (q := 3) 1 1)
        (foldedModAddSetting 17 3 1 1 1).sampling ∧
      GuardedContaminated (foldedModAddSetting 17 3 1 1 1).law Q (1 / 100 : ℝ≥0∞) S_cont ∧
      GuardedSelectionBiased (foldedModAddSetting 17 3 1 1 1).law (fun _ => 1) S_sel ∧
      Sampling.IID (foldedModAddSetting 17 3 1 1 1).law S_iid := by
  have hp : Nat.Prime 17 := by decide
  have hq : Nat.Prime 3 := by decide
  have hqp : 3 < 17 := by omega
  obtain ⟨Q, S_cont, S_sel, S_iid, hp', hq', hqp', hwp, hwor, hcont, hsel, hiid⟩ :=
    witness_foldedModAdd_of_prime_lt 17 3 hp hq hqp
  exact ⟨Q, S_cont, S_sel, S_iid, hp', hq', hqp', hwp, hwor, hcont, hsel, hiid⟩

/-- Exact definitional alignment between `ModArithArchitectures.relabelFoldTarget` and
`FoldedModularAddition.relabelFoldedTarget`. -/
theorem relabelFoldTarget_eq_relabelFoldedTarget {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    relabelFoldTarget p q π_in π_out (a, b) = relabelFoldedTarget π_in π_out (a, b) := by
  rw [relabelFoldTarget_eq]
  rfl

/-- A `CostVector` has strictly positive, finite parameters, FLOPs, memory, and latency
(with finite query budget). -/
def PositiveFiniteCost (c : CostVector) : Prop :=
  0 < c.params ∧ c.params < ⊤ ∧
  0 < c.flops ∧ c.flops < ⊤ ∧
  0 < c.memory ∧ c.memory < ⊤ ∧
  0 < c.latency ∧ c.latency < ⊤ ∧
  c.queries < ⊤

/-- Exact zero-error classification on BOTH Task 1 (`relabelTarget π_in`) and Task 2
(`relabelFoldedTarget π_in π_out` via `foldModHead p q π_in π_out`), paired with positive finite
Task-1 and Task-2 `CostVector`s. -/
def ExactBothTasksWithCost {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (logits : ZMod p × ZMod p → ZMod p → ℝ) (cost : CostVector) : Prop :=
  (∀ a b c : ZMod p, c ≠ relabelTarget π_in (a, b) →
    logits (a, b) c < logits (a, b) (relabelTarget π_in (a, b))) ∧
  (∀ a b : ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out (a, b) →
    foldModHead p q π_in π_out (logits (a, b)) y <
      foldModHead p q π_in π_out (logits (a, b)) (relabelFoldedTarget π_in π_out (a, b))) ∧
  PositiveFiniteCost cost ∧
  PositiveFiniteCost (cost + foldModHeadCost p q)

private theorem positiveFiniteCost_of_nats {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    PositiveFiniteCost ⟨(a : ℕ), (b : ℕ), (c : ℕ), (d : ℕ), 0⟩ := by
  refine ⟨Nat.cast_pos.mpr ha, ENNReal.natCast_lt_top a,
    Nat.cast_pos.mpr hb, ENNReal.natCast_lt_top b,
    Nat.cast_pos.mpr hc, ENNReal.natCast_lt_top c,
    Nat.cast_pos.mpr hd, ENNReal.natCast_lt_top d, ENNReal.zero_lt_top⟩

private theorem positiveFiniteCost_add {c₁ c₂ : CostVector}
    (h₁ : PositiveFiniteCost c₁) (h₂ : PositiveFiniteCost c₂) :
    PositiveFiniteCost (c₁ + c₂) := by
  refine ⟨lt_of_lt_of_le h₁.1 le_self_add, ENNReal.add_lt_top.mpr ⟨h₁.2.1, h₂.2.1⟩,
    lt_of_lt_of_le h₁.2.2.1 le_self_add, ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.1, h₂.2.2.2.1⟩,
    lt_of_lt_of_le h₁.2.2.2.2.1 le_self_add, ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1⟩,
    lt_of_lt_of_le h₁.2.2.2.2.2.2.1 le_self_add,
    ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.1⟩,
    ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.2.2.2, h₂.2.2.2.2.2.2.2.2⟩⟩

private theorem exactBothTasksWithCost_of_exact_logits {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (logits : ZMod p × ZMod p → ZMod p → ℝ) (α : ℝ) (hα : 0 < α)
    (hback : ∀ a b c : ZMod p, logits (a, b) c = if c = relabelTarget π_in (a, b) then α else 0)
    (cost : CostVector) (hcost : PositiveFiniteCost cost)
    (hhead : PositiveFiniteCost (foldModHeadCost p q)) :
    ExactBothTasksWithCost π_in π_out logits cost := by
  refine ⟨?_, ?_, hcost, positiveFiniteCost_add hcost hhead⟩
  · intro a b c hc
    rw [hback a b c, hback a b (relabelTarget π_in (a, b))]
    simp [hc, hα]
  · intro a b y hy
    have harg := (compose_exact_argmax_with_foldMod π_in π_out logits α hα hback a b).2.2 y
    rw [relabelFoldTarget_eq_relabelFoldedTarget] at harg
    exact harg hy

/-- **All-6-Architectures Non-Vacuity Witness (Task 1 `p = 5` & Task 2 `p = 5, q = 2`):**
simultaneously instantiates `QuadMLP`, `DeepReLUMLP`, `OneLayerAttention`, `DepthLTransformer`,
`SelectiveSSM`, and `LTISSM` on BOTH Task 1 (`ZMod 5`) and Task 2 (`ZMod 5 → ZMod 2`) with exact
zero classification error and positive finite `CostVector`s. -/
theorem witness_modArith_all_architectures :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (qmlp : QuadMLP 5 (4 * 5))
      (rmlp : DeepReLUMLP 5 2 (2 * 5))
      (attn : OneLayerAttention 5 (2 * 5) (2 * 5) 2 1)
      (trans : DepthLTransformer 5 2 (2 * 5) (4 * 5) 2 1)
      (sssm : SelectiveSSM 5 (2 * 5))
      (lssm : LTISSM 5 (2 * 5) (3 * 5)),
      ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
        (quadLogits qmlp) (quadMLPCost 5 (4 * 5)) ∧
      ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
        (deepReLULogits rmlp) (deepReLUMLPCost 5 2 (2 * 5)) ∧
      ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
        (attnLogits attn) (oneLayerAttnCost 5 (2 * 5) (2 * 5) 2 1) ∧
      ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
        (depthLTransformerLogits trans) (depthLTransformerCost 5 2 (2 * 5) (4 * 5) 2 1) ∧
      ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
        (selectiveSSMLogits sssm) (selectiveSSMCost 5 (2 * 5)) ∧
      ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
        (ltiSSMLogits lssm) (ltiSSMCost 5 (2 * 5) (3 * 5)) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have h5pos : (0 : ℝ) < (5 : ℝ) := by norm_num
  have hhead : PositiveFiniteCost (foldModHeadCost 5 2) := by
    unfold foldModHeadCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_qmlp : PositiveFiniteCost (quadMLPCost 5 (4 * 5)) := by
    unfold quadMLPCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_rmlp : PositiveFiniteCost (deepReLUMLPCost 5 2 (2 * 5)) := by
    unfold deepReLUMLPCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_attn : PositiveFiniteCost (oneLayerAttnCost 5 (2 * 5) (2 * 5) 2 1) := by
    unfold oneLayerAttnCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_trans : PositiveFiniteCost (depthLTransformerCost 5 2 (2 * 5) (4 * 5) 2 1) := by
    unfold depthLTransformerCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_sssm : PositiveFiniteCost (selectiveSSMCost 5 (2 * 5)) := by
    unfold selectiveSSMCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_lssm : PositiveFiniteCost (ltiSSMCost 5 (2 * 5) (3 * 5)) := by
    unfold ltiSSMCost
    exact positiveFiniteCost_of_nats (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hqmlp : ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
      (quadLogits (fourierQuadMLP (p := 5) π_in)) (quadMLPCost 5 (4 * 5)) :=
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (quadMLP_exact_logits (p := 5) π_in) _ hc_qmlp hhead
  have hrmlp : ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
      (deepReLULogits (constructDeepReLUMLP (p := 5) 2 (2 * 5) π_in))
      (deepReLUMLPCost 5 2 (2 * 5)) :=
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 1 zero_lt_one
      (fun a b c => by simpa [oneHot] using
        deepReLUMLP_exact_logits (p := 5) (L := 2) (m := 2 * 5) le_rfl le_rfl π_in a b c) _
      hc_rmlp hhead
  have hattn : ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
      (attnLogits (fourierOneLayerAttn (p := 5) π_in))
      (oneLayerAttnCost 5 (2 * 5) (2 * 5) 2 1) :=
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (transformer_exact_logits (p := 5) π_in) _ hc_attn hhead
  have htrans : ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
      (depthLTransformerLogits (fourierDepthLTransformer (p := 5) 2 (2 * 5) π_in))
      (depthLTransformerCost 5 2 (2 * 5) (4 * 5) 2 1) :=
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (depthL_transformer_exact_logits (p := 5) (L := 2) (d := 2 * 5) (by omega) le_rfl π_in) _
      hc_trans hhead
  have hsssm : ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
      (selectiveSSMLogits (fourierSelectiveSSM (p := 5) π_in))
      (selectiveSSMCost 5 (2 * 5)) :=
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (selectiveSSM_exact_logits (p := 5) π_in) _ hc_sssm hhead
  have hlssm : ExactBothTasksWithCost (p := 5) (q := 2) π_in π_out
      (ltiSSMLogits (fourierLTISSM (p := 5) π_in))
      (ltiSSMCost 5 (2 * 5) (3 * 5)) :=
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (ltiSSM_exact_logits (p := 5) π_in) _ hc_lssm hhead
  exact ⟨π_in, π_out, fourierQuadMLP π_in, constructDeepReLUMLP 2 (2 * 5) π_in,
    fourierOneLayerAttn π_in, fourierDepthLTransformer 2 (2 * 5) π_in,
    fourierSelectiveSSM π_in, fourierLTISSM π_in,
    hqmlp, hrmlp, hattn, htrans, hsssm, hlssm⟩

/-! ## Section 3: Drop-One Countermodels Certifying Minimality (`proved_subset_minimal`) -/

/-- **Drop-one countermodel for `q < p` in Task 2:** taking primes `p = 3, q = 5` (dropping
`q < p` while keeping both moduli prime) makes `FoldedModularAddition.foldMod 3 5` injective and
refutes `foldedModAdd_not_left_cancel`. -/
theorem countermodel_task2_drop_q_lt_p :
    Nat.Prime 3 ∧
    Nat.Prime 5 ∧
    ¬ (5 < 3) ∧
    Function.Injective (OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 3 5) ∧
    ¬ (∃ a b₁ b₂ : ZMod 3,
        b₁ ≠ b₂ ∧ foldedModAdd 3 5 (a, b₁) = foldedModAdd 3 5 (a, b₂)) := by
  have hp3 : Nat.Prime 3 := by decide
  have hq5 : Nat.Prime 5 := by decide
  have hinj : Function.Injective
      (OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 3 5) :=
    foldedModAdd_trivial_of_le 3 5 (by omega)
  have hcancel : ¬ (∃ a b₁ b₂ : ZMod 3,
      b₁ ≠ b₂ ∧ foldedModAdd 3 5 (a, b₁) = foldedModAdd 3 5 (a, b₂)) := by
    rintro ⟨a, b₁, b₂, hne, heq⟩
    exact hne (foldedModAdd_left_cancel_of_le 3 5 (by omega) a b₁ b₂ heq)
  exact ⟨hp3, hq5, by omega, hinj, hcancel⟩

/-- **Drop-one countermodel for primality / `¬ (q ∣ p)` in Task 2:** taking `p = 6, q = 3`
(where `3 < 6` STILL holds, but `3 ∣ 6`) makes `FoldedModularAddition.foldMod 6 3` an additive
group homomorphism, makes `foldedModAdd 6 3` satisfy `Task.IsAddHom`, and destroys
`foldMod_aperiodic` via the explicit nonzero period `d = 3 ≠ 0` in `ZMod 6`. -/
theorem countermodel_task2_drop_coprime :
    3 < 6 ∧
    3 ∣ 6 ∧
    (∀ a b : ZMod 6,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (a + b) =
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 a +
          OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 b) ∧
    Task.IsAddHom (foldedModAdd 6 3) ∧
    ((3 : ZMod 6) ≠ 0 ∧
      ∀ s : ZMod 6,
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (s + 3) =
          OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 s) ∧
    ¬ (∀ d : ZMod 6,
        (∀ s : ZMod 6,
          OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (s + d) =
            OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 s) ↔ d = 0) := by
  have hdvd : 3 ∣ 6 := ⟨2, by norm_num⟩
  have hadd : ∀ a b : ZMod 6,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (a + b) =
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 a +
          OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 b := by
    intro a b
    unfold OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod
    apply ZMod.val_injective 3
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd,
      ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_add_mod]
  have hhom : Task.IsAddHom (foldedModAdd 6 3) := by
    refine ⟨{ toFun := foldedModAdd 6 3
              map_zero' := by
                change OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (0 + 0) = 0
                simp [OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod]
              map_add' := fun x y => by
                change OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3
                    ((x.1 + y.1) + (x.2 + y.2)) =
                  OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (x.1 + x.2) +
                    OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (y.1 + y.2)
                have hre : (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2) := by ring
                rw [hre, hadd] }, rfl⟩
  have h3ne0 : (3 : ZMod 6) ≠ 0 := by decide
  have hper3 : ∀ s : ZMod 6,
      OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (s + 3) =
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 s := by
    intro s
    rw [hadd s 3]
    have hfold3 :
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 3 = 0 := by
      decide
    rw [hfold3, add_zero]
  have hnot_aper : ¬ (∀ d : ZMod 6,
      (∀ s : ZMod 6,
        OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 (s + d) =
          OpenTheory.Assumptions.Instances.FoldedModularAddition.foldMod 6 3 s) ↔ d = 0) := by
    intro h
    exact h3ne0 ((h 3).mp hper3)
  exact ⟨by omega, hdvd, hadd, hhom, ⟨h3ne0, hper3⟩, hnot_aper⟩

/-- **Drop-one countermodel for one-hot encoding in Task 1:** on `ZMod 3`, one-hot encoding is
exact `π`-metric invariant (`L₂² = 2` for every distinct pair), whereas replacing it with integer
`valEncoding` breaks `π`-metric invariance (wrapping `valEncoding_perm_distorts_metric`). -/
theorem countermodel_task1_drop_oneHot :
    (∀ (π : Equiv.Perm (ZMod 3)) (a b : ZMod 3), a ≠ b →
      ∑ i : ZMod 3, (oneHot (π a) i - oneHot (π b) i) ^ 2 =
        ∑ i : ZMod 3, (oneHot a i - oneHot b i) ^ 2) ∧
    ¬ (∀ (π : Equiv.Perm (ZMod 3)) (a b c : ZMod 3),
        |(valEncoding (π a, π c)).1 - (valEncoding (π b, π c)).1| =
          |(valEncoding (a, c)).1 - (valEncoding (b, c)).1|) := by
  constructor
  · intro π a b hab
    have hpi : π a ≠ π b := fun h => hab (π.injective h)
    rw [oneHot_l2Sq_dist hpi, oneHot_l2Sq_dist hab]
  · intro hinv
    have hswap := hinv (Equiv.swap (1 : ZMod 3) 2) 0 1 0
    exact valEncoding_perm_distorts_metric (p := 3) le_rfl hswap

/-- **Drop-one countermodel for `n ≤ Fintype.card X` in `Sampling.WithoutReplacement`:**
on `X = Bool` (`Fintype.card Bool = 2`) with `n = 3 > 2`, raw `Sampling.WithoutReplacement`
collapses to the zero measure (`S = 0`, `S Set.univ = 0`, NOT a probability measure). -/
theorem countermodel_task1_drop_withoutReplacement_le_card :
    ∃ S : Measure (Fin 3 → Bool × Bool),
      Fintype.card Bool < 3 ∧
      Sampling.WithoutReplacement (Kernel.deterministic id measurable_id) S ∧
      S = 0 ∧
      S Set.univ = 0 ∧
      ¬ IsProbabilityMeasure S := by
  let κ : Kernel Bool Bool := Kernel.deterministic id measurable_id
  let S : Measure (Fin 3 → Bool × Bool) :=
    (uniformOn {x : Fin 3 → Bool | Function.Injective x}).bind (Sampling.labelled κ)
  have hlt : Fintype.card Bool < 3 := by
    rw [Fintype.card_bool]
    omega
  have hempty : ({x : Fin 3 → Bool | Function.Injective x} : Set (Fin 3 → Bool)) = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hinj
    have hle := Fintype.card_le_of_injective x hinj
    rw [Fintype.card_fin, Fintype.card_bool] at hle
    omega
  have hS0 : S = 0 := by
    dsimp only [S]
    have hu0 : uniformOn (∅ : Set (Fin 3 → Bool)) = 0 := by
      simp [uniformOn, ProbabilityTheory.cond]
    rw [hempty, hu0]
    ext A hA
    rw [Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
    simp
  have hSuniv : S Set.univ = 0 := by
    rw [hS0]
    simp
  have hnotProb : ¬ IsProbabilityMeasure S := by
    intro hprob
    have h1 : S Set.univ = 1 := @measure_univ _ _ S hprob
    rw [hSuniv] at h1
    exact zero_ne_one h1
  exact ⟨S, hlt, rfl, hS0, hSuniv, hnotProb⟩

/-- **Drop-one countermodel for the small-contamination bound (`ε ≤ 1 / (36 * p)`) in Task 1:**
at `p = 7` and `ε = 6 / 7 ≤ 1` (violating `ε ≤ 1 / (36 * 7)`), two distinct Task-1 targets
`relabelTarget 1` and `relabelTarget (Equiv.swap 1 2)` induce IDENTICAL guarded contaminated
dataset laws (`tvDist S₁ S₂ = 0`) for EVERY sample size `n`, forcing worst-case exact-recovery
error at least `1 / 2` for every estimator. -/
theorem countermodel_task1_drop_contamination_small (n : ℕ) :
    ∃ (Q₁ Q₂ : Measure ((ZMod 7 × ZMod 7) × ZMod 7))
      (S₁ S₂ : Measure (Fin n → (ZMod 7 × ZMod 7) × ZMod 7)),
      GuardedContaminated (iidExampleLaw 7 1) Q₁ (ENNReal.ofReal (6 / (7 : ℝ))) S₁ ∧
      GuardedContaminated (iidExampleLaw 7 (Equiv.swap (1 : ZMod 7) 2)) Q₂
        (ENNReal.ofReal (6 / (7 : ℝ))) S₂ ∧
      relabelTarget (p := 7) (Equiv.swap 1 2) ≠ relabelTarget (p := 7) 1 ∧
      ¬ (ENNReal.ofReal (6 / (7 : ℝ)) ≤ ENNReal.ofReal (1 / (36 * (7 : ℝ)))) ∧
      Probability.tvDist S₁ S₂ = 0 ∧
      (∀ A : (Fin n → (ZMod 7 × ZMod 7) × ZMod 7) → (ZMod 7 × ZMod 7 → ZMod 7),
        ENNReal.ofReal (1 / 2) ≤
          max (S₁ {d | A d ≠ relabelTarget (p := 7) 1})
              (S₂ {d | A d ≠ relabelTarget (p := 7) (Equiv.swap 1 2)})) := by
  have hε_hi : ENNReal.ofReal (6 / (7 : ℝ)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (by norm_num)
  have hnot_small : ¬ (ENNReal.ofReal (6 / (7 : ℝ)) ≤ ENNReal.ofReal (1 / (36 * (7 : ℝ)))) := by
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)]
    norm_num
  have hne : relabelTarget (p := 7) (Equiv.swap 1 2) ≠ relabelTarget (p := 7) 1 :=
    swap_one_two_ne_target_one (p := 7) (by omega)
  obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv, hminimax, _⟩ :=
    contaminated_breakdown_leCam_lower_bound (p := 7) (by omega) 1 n le_rfl hε_hi
  rw [one_mul] at hG₂ hminimax
  exact ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, hne, hnot_small, htv, hminimax⟩

/-- **Drop-one countermodel for readout width `p ≤ m` across architectures:**
dropping `p ≤ m` at `p = 3, m = 2` makes it impossible for ANY width-2 linear-readout model
(and in particular any `QuadMLP 3 2` or `SelectiveSSM 3 2`) to realize exact scaled one-hot
indicator logits for `relabelTarget (p := 3) 1`. -/
theorem countermodel_arch_drop_width_ge_p :
    ¬ (3 ≤ 2) ∧
    (¬ ∃ (U : ZMod 3 → Fin 2 → ℝ) (h : ZMod 3 × ZMod 3 → Fin 2 → ℝ) (α : ℝ),
        α ≠ 0 ∧
        ∀ a b c : ZMod 3,
          (∑ j : Fin 2, U c j * h (a, b) j) =
            if c = relabelTarget (p := 3) 1 (a, b) then α else 0) ∧
    (¬ ∃ (θ : QuadMLP 3 2) (α : ℝ),
        α ≠ 0 ∧
        ∀ a b c : ZMod 3,
          quadLogits θ (a, b) c =
            if c = relabelTarget (p := 3) 1 (a, b) then α else 0) ∧
    (¬ ∃ (θ : SelectiveSSM 3 2) (α : ℝ),
        α ≠ 0 ∧
        ∀ a b c : ZMod 3,
          selectiveSSMLogits θ (a, b) c =
            if c = relabelTarget (p := 3) 1 (a, b) then α else 0) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rintro ⟨U, h, α, hα, hexact⟩
    have hle : 3 ≤ 2 :=
      linear_readout_width_lower_bound_oneHot (p := 3) (m := 2) 1 U h α hα hexact
    omega
  · rintro ⟨θ, α, hα, hexact⟩
    have hle : 3 ≤ 2 :=
      quadMLP_width_lower_bound (p := 3) (m := 2) 1 θ α hα hexact
    omega
  · rintro ⟨θ, α, hα, hexact⟩
    have hle : 3 ≤ 2 :=
      ssm_state_dim_lower_bound (p := 3) (d_s := 2) 1 θ α 0 hα (by simpa using hα) hexact
    omega

/-! ## Section 4: Exact Premise-Matched Regime Witnesses (Task 1 & Task 2) -/

/-- **Exact non-vacuity witness for Task 1's `distance_stratified_recovery_bound` at `p = 67`:**
exhibits `π = 1`, `n = 67 * 67`, `δ = 1 / 10`, and the guarded without-replacement law `S`,
proving `8 * 67 * log (4 * 67 / (1 / 10)) ≤ 67²` (`4 * 67 * 10 = 2680 < 2.7^8 < exp 8`, so
`8 * 67 * log 2680 < 4288 < 4489 = 67²`) and applying `distance_stratified_recovery_bound`
directly to certify non-vacuity with error probability at most `1 / 10`. -/
theorem witness_relabelModAdd_p67 :
    ∃ (π : Equiv.Perm (ZMod 67))
      (S : Measure (Fin (67 * 67) → (ZMod 67 × ZMod 67) × ZMod 67)),
      Nat.Prime 67 ∧
      1 ≤ 67 * 67 ∧
      GuardedWithoutReplacement (relabelTask (p := 67) π) S ∧
      Sampling.WithoutReplacement (relabelTask (p := 67) π) S ∧
      8 * (67 : ℝ) * Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) ≤ (67 * 67 : ℝ) ∧
      S {d | ∃ f ∈ hypothesisClass 67, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal (1 / 10 : ℝ) := by
  let π : Equiv.Perm (ZMod 67) := 1
  let S : Measure (Fin (67 * 67) → (ZMod 67 × ZMod 67) × ZMod 67) :=
    (uniformOn {x : Fin (67 * 67) → ZMod 67 × ZMod 67 | Function.Injective x}).bind
      (Sampling.labelled (relabelTask (p := 67) π))
  have hprime67 : Nat.Prime 67 := by decide
  have h1le : 1 ≤ 67 * 67 := by decide
  have hcard67 : 67 * 67 ≤ Fintype.card (ZMod 67 × ZMod 67) := by
    rw [Fintype.card_prod, ZMod.card]
  have hguard : GuardedWithoutReplacement (relabelTask (p := 67) π) S :=
    ⟨rfl, h1le, hcard67⟩
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt_exp : 4 * (67 : ℝ) / (1 / 10 : ℝ) < Real.exp 8 := by
    have hexp8 : (2.7 : ℝ) ^ 8 < Real.exp 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he27 (by norm_num) (by norm_num)
    have hnum : 4 * (67 : ℝ) / (1 / 10 : ℝ) < (2.7 : ℝ) ^ 8 := by norm_num
    exact hnum.trans hexp8
  have hlog8 : Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) < 8 := by
    have h := Real.log_lt_log (by norm_num) hlt_exp
    rwa [Real.log_exp] at h
  have hsample : 8 * (67 : ℝ) * Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) ≤ (67 * 67 : ℝ) := by
    linarith
  have hsample_cast :
      8 * (67 : ℝ) * Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) ≤ ((67 * 67 : ℕ) : ℝ) := by
    norm_num at hsample ⊢
    linarith
  have hbound :=
    distance_stratified_recovery_bound (p := 67) (by omega) π le_rfl (by norm_num) (by norm_num)
      (S := S) rfl hsample_cast
  exact ⟨π, S, hprime67, h1le, hguard, rfl, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 1's `contaminated_minEmpErr_recovery_bound`:**
concrete `p = 5`, `π = 1`, `ε = ENNReal.ofReal (1 / (36 * 5))`, `n = 1200`, `δ = 1 / 2`, and
guarded contaminated law `S`, satisfying `ε ≤ 1 / (36 * 5)`, `n ≥ 48 * 5 * log (6 * 5 / (1 / 2))`,
and applying `contaminated_minEmpErr_recovery_bound` directly. -/
theorem witness_relabel_contaminated_recovery :
    ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ)
      (Q : Measure ((ZMod 5 × ZMod 5) × ZMod 5)) (ε : ℝ≥0∞)
      (S : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 5)),
      Nat.Prime 5 ∧
      GuardedContaminated (iidExampleLaw 5 π) Q ε S ∧
      ε ≤ ENNReal.ofReal (1 / (36 * (5 : ℝ))) ∧
      48 * (5 : ℝ) * Real.log (6 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ (n : ℝ) ∧
      S {d | ∃ f ∈ hypothesisClass 5, f ≠ relabelTarget π ∧
          empErrRate d f ≤ empErrRate d (relabelTarget π)} ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let Q : Measure ((ZMod 5 × ZMod 5) × ZMod 5) := Measure.dirac ((0, 0), 0)
  let ε : ℝ≥0∞ := ENNReal.ofReal (1 / (36 * (5 : ℝ)))
  let S : Measure (Fin 1200 → (ZMod 5 × ZMod 5) × ZMod 5) :=
    StatLean.StatisticalLearning.sampleLaw ((1 - ε) • iidExampleLaw 5 π + ε • Q) 1200
  have hprime5 : Nat.Prime 5 := by decide
  have hε_le1 : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hguard : GuardedContaminated (iidExampleLaw 5 π) Q ε S :=
    ⟨rfl, instIsProbabilityMeasureIidExampleLaw π, inferInstance, hε_le1⟩
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt_exp : 6 * (5 : ℝ) / (1 / 2 : ℝ) < Real.exp 5 := by
    have hexp5 : (2.7 : ℝ) ^ 5 < Real.exp 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he27 (by norm_num) (by norm_num)
    have hnum : 6 * (5 : ℝ) / (1 / 2 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
    exact hnum.trans hexp5
  have hlog5 : Real.log (6 * (5 : ℝ) / (1 / 2 : ℝ)) < 5 := by
    have h := Real.log_lt_log (by norm_num) hlt_exp
    rwa [Real.log_exp] at h
  have hsample : 48 * (5 : ℝ) * Real.log (6 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ ((1200 : ℕ) : ℝ) := by
    norm_num at hlog5 ⊢
    linarith
  have hbound :=
    contaminated_minEmpErr_recovery_bound (p := 5) (by omega) π hguard le_rfl
      (by norm_num) (by norm_num) hsample
  exact ⟨π, 1200, Q, ε, S, hprime5, hguard, le_rfl, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 1's `contaminated_breakdown_leCam_lower_bound`:**
concrete `p = 7`, `π = 1`, `n = 1`, `ε = ENNReal.ofReal (6 / 7)`, witnessing `4 ≤ 7`,
`6 / 7 ≤ ε ≤ 1`, and guarded indistinguishable contaminated dataset laws `S₁, S₂` with
`tvDist S₁ S₂ = 0`. -/
theorem witness_relabel_contaminated_breakdown :
    ∃ (π : Equiv.Perm (ZMod 7)) (n : ℕ) (ε : ℝ≥0∞)
      (Q₁ Q₂ : Measure ((ZMod 7 × ZMod 7) × ZMod 7))
      (S₁ S₂ : Measure (Fin n → (ZMod 7 × ZMod 7) × ZMod 7)),
      Nat.Prime 7 ∧
      4 ≤ 7 ∧
      ENNReal.ofReal (6 / (7 : ℝ)) ≤ ε ∧
      ε ≤ 1 ∧
      GuardedContaminated (iidExampleLaw 7 π) Q₁ ε S₁ ∧
      GuardedContaminated (iidExampleLaw 7 (π * Equiv.swap 1 2)) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π : Equiv.Perm (ZMod 7) := 1
  let ε : ℝ≥0∞ := ENNReal.ofReal (6 / (7 : ℝ))
  have hprime7 : Nat.Prime 7 := by decide
  have hε_hi : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv, _, _⟩ :=
    contaminated_breakdown_leCam_lower_bound (p := 7) (by omega) π 1 le_rfl hε_hi
  exact ⟨π, 1, ε, Q₁, Q₂, S₁, S₂, hprime7, by omega, le_rfl, hε_hi, hG₁, hG₂, htv⟩

/-- **Exact premise-matched witness for Task 1's `selectionBiased_recovery_bound`:**
concrete `p = 5`, `π = 1`, `c = 1 / 2`, `sel = fun _ => 1`, `δ = 1 / 2`, and `n = 300`,
witnessing `GuardedSelectionBiased`, the uniform lower weight bound `sel / Z ≥ 1 / 2`,
`n ≥ (8 * 5 / (1 / 2)) * log (4 * 5 / (1 / 2))`, and applying `selectionBiased_recovery_bound`. -/
theorem witness_relabel_selectionBiased_recovery :
    ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ)
      (sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞)
      (S : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 5)),
      Nat.Prime 5 ∧
      GuardedSelectionBiased (iidExampleLaw 5 π) sel S ∧
      (∀ x : ZMod 5 × ZMod 5,
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw 5 π) ∧
      (8 * (5 : ℝ) / (1 / 2 : ℝ)) * Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ (n : ℝ) ∧
      S {d | ∃ f ∈ hypothesisClass 5, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞ := fun _ => 1
  let S : Measure (Fin 300 → (ZMod 5 × ZMod 5) × ZMod 5) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ z, sel z ∂iidExampleLaw 5 π)⁻¹ • (iidExampleLaw 5 π).withDensity sel) 300
  have hprime5 : Nat.Prime 5 := by decide
  have hZ : ∫⁻ z, sel z ∂iidExampleLaw 5 π = 1 := by
    simp [sel]
  have hguard : GuardedSelectionBiased (iidExampleLaw 5 π) sel S :=
    ⟨rfl, by rw [hZ]; exact one_ne_zero, by rw [hZ]; exact ENNReal.one_ne_top⟩
  have hlow : ∀ x : ZMod 5 × ZMod 5,
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw 5 π := by
    intro x
    rw [hZ, div_one]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow_lt : (4 * (5 : ℝ) / (1 / 2 : ℝ)) ^ 4 < Real.exp 15 := by
    have hexp15 : (2.718 : ℝ) ^ 15 < Real.exp 15 := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (4 * (5 : ℝ) / (1 / 2 : ℝ)) ^ 4 < (2.718 : ℝ) ^ 15 := by norm_num
    exact hnum.trans hexp15
  have hlog_lt : Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) < 15 / 4 := by
    have h := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow, Real.log_exp] at h
    norm_num at h ⊢
    linarith
  have hsample :
      (8 * (5 : ℝ) / (1 / 2 : ℝ)) * Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ ((300 : ℕ) : ℝ) := by
    norm_num at hlog_lt ⊢
    linarith
  have hbound :=
    selectionBiased_recovery_bound (p := 5) (by omega) π hguard (by norm_num) (by norm_num) hlow
      (by norm_num) (by norm_num) hsample
  exact ⟨π, 300, sel, S, hprime5, hguard, hlow, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 1's `selectionBiased_blindSpot_lower_bound`:**
concrete `p = 5`, `π = 1`, `u = 1`, `v = 2`, explicit weight function
`sel z = if z.1 ∈ touchSet 1 1 ∪ touchSet 1 2 then 0 else 1` vanishing identically on
`touchSet 1 1 ∪ touchSet 1 2` while retaining positive finite integral via `(0, 0) ∉ touchSet 1 1 ∪ touchSet 1 2`,
satisfying `GuardedSelectionBiased` and forcing `tvDist S₁ S₂ = 0`. -/
theorem witness_relabel_selectionBiased_blindSpot :
    ∃ (π : Equiv.Perm (ZMod 5)) (u v : ZMod 5) (n : ℕ)
      (sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞)
      (S₁ S₂ : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 5)),
      5 ≤ 5 ∧
      u ≠ v ∧
      (∀ x ∈ touchSet π u ∪ touchSet π v,
        sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0) ∧
      GuardedSelectionBiased (iidExampleLaw 5 π) sel S₁ ∧
      Sampling.SelectionBiased (iidExampleLaw 5 (Equiv.swap u v * π)) sel S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π : Equiv.Perm (ZMod 5) := 1
  let u : ZMod 5 := 1
  let v : ZMod 5 := 2
  have huv : u ≠ v := by decide
  let B : Finset (ZMod 5 × ZMod 5) := touchSet π u ∪ touchSet π v
  let sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞ := fun z => if z.1 ∈ B then 0 else 1
  let S₁ : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 5) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ z, sel z ∂iidExampleLaw 5 π)⁻¹ • (iidExampleLaw 5 π).withDensity sel) 1
  let S₂ : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 5) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ z, sel z ∂iidExampleLaw 5 (Equiv.swap u v * π))⁻¹ •
        (iidExampleLaw 5 (Equiv.swap u v * π)).withDensity sel) 1
  have hblind : ∀ x ∈ touchSet π u ∪ touchSet π v,
      sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0 := by
    intro x hx
    exact ⟨ite_eq_left_iff.mpr fun h => absurd hx h, ite_eq_left_iff.mpr fun h => absurd hx h⟩
  have h00_not : ((0 : ZMod 5), (0 : ZMod 5)) ∉ B := by
    intro hmem
    simp only [B, Finset.mem_union, touchSet, Finset.mem_filter, Finset.mem_univ, true_and,
      relabelTarget_one, add_zero, u, v, π] at hmem
    rcases hmem with (h | h | h) | (h | h | h) <;> exact absurd h (by decide)
  have hZ_ne0 : ∫⁻ z, sel z ∂iidExampleLaw 5 π ≠ 0 := by
    rw [iidExampleLaw_eq_map, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    have hpt_pos : (0 : ℝ≥0∞) < uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) {((0 : ZMod 5), 0)} := by
      rw [uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _),
        Fintype.card_prod, ZMod.card]
      exact ENNReal.div_pos one_ne_zero (by norm_num)
    have hle : uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) {((0 : ZMod 5), 0)} ≤
        ∫⁻ x, sel (x, relabelTarget π x) ∂uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) := by
      calc uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) {((0 : ZMod 5), 0)}
          = ∫⁻ x, ({((0 : ZMod 5), (0 : ZMod 5))} : Set (ZMod 5 × ZMod 5)).indicator 1 x
              ∂uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) := by
            rw [lintegral_indicator_one (measurableSet_singleton _)]
        _ ≤ ∫⁻ x, sel (x, relabelTarget π x) ∂uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x = ((0 : ZMod 5), 0)
            · subst hx
              simp [sel, h00_not]
            · simp [Set.indicator_of_notMem, hx]
    exact ne_of_gt (lt_of_lt_of_le hpt_pos hle)
  have hZ_top : ∫⁻ z, sel z ∂iidExampleLaw 5 π ≠ ⊤ := by
    have hle1 : ∫⁻ z, sel z ∂iidExampleLaw 5 π ≤ 1 := by
      calc ∫⁻ z, sel z ∂iidExampleLaw 5 π
          ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂iidExampleLaw 5 π := lintegral_mono fun z => by
            dsimp only [sel]; split_ifs <;> simp
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hG₁ : GuardedSelectionBiased (iidExampleLaw 5 π) sel S₁ := ⟨rfl, hZ_ne0, hZ_top⟩
  have hS₂ : Sampling.SelectionBiased (iidExampleLaw 5 (Equiv.swap u v * π)) sel S₂ := rfl
  obtain ⟨_, _, htv⟩ := selectionBiased_blindSpot_eq π hblind hG₁ hS₂
  exact ⟨π, u, v, 1, sel, S₁, S₂, le_rfl, huv, hblind, hG₁, hS₂, htv⟩

/-- **Exact premise-matched witness for Task 2's `card_foldedTargetStabilizer_lt_relabelTargetStabilizer`:**
concrete prime pair `(p, q) = (5, 2)` exhibiting the non-identity order-2 seam reflection
`(seamFlipIn 5, seamFlipOut 5 2)` and witnessing `Nat.Prime 5 ∧ Nat.Prime 2 ∧ 2 < 5 ∧ 5 ≤ 5`
together with strict stabilizer collapse `|Stab_Task2| < |Stab_Task1|`. -/
theorem witness_folded_stabilizer_collapse_p5 :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      2 < 5 ∧
      5 ≤ 5 ∧
      relabelFoldedTarget π_in π_out = foldedModAdd 5 2 ∧
      Fintype.card (foldedTargetStabilizer 5 2) <
        Fintype.card (relabelTargetStabilizer 5) := by
  have hp5 : Nat.Prime 5 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have hodd5 : Odd 5 := ⟨2, by omega⟩
  have hstab : relabelFoldedTarget (seamFlipIn 5) (seamFlipOut 5 2) = foldedModAdd 5 2 :=
    relabelFoldedTarget_seamFlip 5 2 hodd5
  have hlt :=
    card_foldedTargetStabilizer_lt_relabelTargetStabilizer 5 2 hp5 hq2 (by omega) le_rfl
  exact ⟨seamFlipIn 5, seamFlipOut 5 2, hp5, hq2, by omega, le_rfl, hstab, hlt⟩

/-- **Exact premise-matched witness for Task 2's `folded_contaminated_minEmpErr_recovery_bound`:**
concrete `(p, q) = (5, 2)`, `Δ = 1 / 2`, `ε = ENNReal.ofReal (1 / 12)` (`ε ≤ Δ / 6`), `δ = 1 / 2`,
and `n = 500`, satisfying `GuardedContaminated`, the sample-complexity bound, and applying
`folded_contaminated_minEmpErr_recovery_bound` directly. -/
theorem witness_folded_contaminated_recovery :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ)
      (Q : Measure ((ZMod 5 × ZMod 5) × ZMod 2)) (ε : ℝ≥0∞)
      (S : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      2 < 5 ∧
      GuardedContaminated (foldedIidExampleLaw 5 2 π_in π_out) Q ε S ∧
      ε ≤ ENNReal.ofReal ((1 / 2 : ℝ) / 6) ∧
      (18 / (1 / 2 : ℝ)) *
        Real.log (2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        (n : ℝ) ∧
      S {d | ∃ h ∈ foldedHypothesisClass 5 2,
          (1 / 2 : ℝ) ≤ foldedDisagreeFrac h (relabelFoldedTarget π_in π_out) ∧
          foldedEmpErrRate d h ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let Q : Measure ((ZMod 5 × ZMod 5) × ZMod 2) := Measure.dirac ((0, 0), 0)
  let ε : ℝ≥0∞ := ENNReal.ofReal (1 / (12 : ℝ))
  let S : Measure (Fin 500 → (ZMod 5 × ZMod 5) × ZMod 2) :=
    StatLean.StatisticalLearning.sampleLaw
      ((1 - ε) • foldedIidExampleLaw 5 2 π_in π_out + ε • Q) 500
  have hp5 : Nat.Prime 5 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have hε_le1 : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hε_le : ε ≤ ENNReal.ofReal ((1 / 2 : ℝ) / 6) :=
    ENNReal.ofReal_le_ofReal (by norm_num)
  have hguard : GuardedContaminated (foldedIidExampleLaw 5 2 π_in π_out) Q ε S :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out, inferInstance, hε_le1⟩
  have hfac : (Nat.factorial 5 * Nat.factorial 2) / 2 = 120 := by decide
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt_exp :
      2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ) < Real.exp 9 := by
    rw [hfac]
    have hexp9 : (2 : ℝ) ^ 9 < Real.exp 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
    have hnum : 2 * ((120 : ℕ) : ℝ) / (1 / 2 : ℝ) < (2 : ℝ) ^ 9 := by norm_num
    exact hnum.trans hexp9
  have hlog9 :
      Real.log (2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < 9 := by
    have hpos : (0 : ℝ) < 2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ) := by
      rw [hfac]; norm_num
    have h := Real.log_lt_log hpos hlt_exp
    rwa [Real.log_exp] at h
  have hsample :
      (18 / (1 / 2 : ℝ)) *
        Real.log (2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        ((500 : ℕ) : ℝ) := by
    have h500 : ((500 : ℕ) : ℝ) = 500 := by norm_num
    rw [h500]
    linarith
  have hbound :=
    folded_contaminated_minEmpErr_recovery_bound hp5 hq2 (by omega) π_in π_out hguard
      (by norm_num) hε_le (by norm_num) (by norm_num) hsample
  exact ⟨π_in, π_out, 500, Q, ε, S, hp5, hq2, by omega, hguard, hε_le, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 2's `folded_contaminated_breakdown_leCam_lower_bound`:**
concrete `(p, q) = (5, 2)`, `ε = ENNReal.ofReal (4 / 5)` (`4 / 5 ≤ ε ≤ 1`), `n = 1`, witnessing
every premise and producing guarded indistinguishable contaminated laws `S₁, S₂` with
`tvDist S₁ S₂ = 0`. -/
theorem witness_folded_contaminated_breakdown :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ) (ε : ℝ≥0∞)
      (Q₁ Q₂ : Measure ((ZMod 5 × ZMod 5) × ZMod 2))
      (S₁ S₂ : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      2 < 5 ∧
      ENNReal.ofReal (4 / (5 : ℝ)) ≤ ε ∧
      ε ≤ 1 ∧
      GuardedContaminated (foldedIidExampleLaw 5 2 π_in π_out) Q₁ ε S₁ ∧
      GuardedContaminated
        (foldedIidExampleLaw 5 2 (Equiv.swap (0 : ZMod 5) 1 * π_in) π_out) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let ε : ℝ≥0∞ := ENNReal.ofReal (4 / (5 : ℝ))
  have hp5 : Nat.Prime 5 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have hε_hi : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv, _, _⟩ :=
    folded_contaminated_breakdown_leCam_lower_bound hp5 hq2 (by omega) le_rfl π_in π_out 1
      le_rfl hε_hi
  exact ⟨π_in, π_out, 1, ε, Q₁, Q₂, S₁, S₂, hp5, hq2, by omega, le_rfl, hε_hi, hG₁, hG₂, htv⟩

/-- **Exact premise-matched witness for Task 2's `folded_selectionBiased_blindSpot_lower_bound`:**
concrete `(p, q) = (5, 2)`, `π_in = 1`, `π_out = 1`, `u = 0`, `v = 1`, explicit selection weight
`sel z = if z.1 ∈ inputTouchSet 0 ∪ inputTouchSet 1 then 0 else 1` (positive at `(2, 2)` since
`2 ≠ 0` and `2 ≠ 1`), witnessing `GuardedSelectionBiased` and forcing `tvDist S₁ S₂ = 0`. -/
theorem witness_folded_selectionBiased_blindSpot :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (u v : ZMod 5) (n : ℕ)
      (sel : (ZMod 5 × ZMod 5) × ZMod 2 → ℝ≥0∞)
      (S₁ S₂ : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      u ≠ v ∧
      (∀ x ∈ inputTouchSet u ∪ inputTouchSet v,
        sel (x, relabelFoldedTarget π_in π_out x) = 0 ∧
        sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0) ∧
      GuardedSelectionBiased (foldedIidExampleLaw 5 2 π_in π_out) sel S₁ ∧
      Sampling.SelectionBiased
        (foldedIidExampleLaw 5 2 (Equiv.swap u v * π_in) π_out) sel S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let u : ZMod 5 := 0
  let v : ZMod 5 := 1
  have hp5 : Nat.Prime 5 := by decide
  have hq2 : Nat.Prime 2 := by decide
  have huv : u ≠ v := by decide
  let B : Finset (ZMod 5 × ZMod 5) := inputTouchSet u ∪ inputTouchSet v
  let sel : (ZMod 5 × ZMod 5) × ZMod 2 → ℝ≥0∞ := fun z => if z.1 ∈ B then 0 else 1
  let S₁ : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 2) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out)⁻¹ •
        (foldedIidExampleLaw 5 2 π_in π_out).withDensity sel) 1
  let S₂ : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 2) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 (Equiv.swap u v * π_in) π_out)⁻¹ •
        (foldedIidExampleLaw 5 2 (Equiv.swap u v * π_in) π_out).withDensity sel) 1
  have hblind : ∀ x ∈ inputTouchSet u ∪ inputTouchSet v,
      sel (x, relabelFoldedTarget π_in π_out x) = 0 ∧
      sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0 := by
    intro x hx
    exact ⟨ite_eq_left_iff.mpr fun h => absurd hx h, ite_eq_left_iff.mpr fun h => absurd hx h⟩
  have h22_not : ((2 : ZMod 5), (2 : ZMod 5)) ∉ B := by
    intro hmem
    simp only [B, Finset.mem_union, inputTouchSet, Finset.mem_filter, Finset.mem_univ, true_and,
      u, v] at hmem
    rcases hmem with (h | h) | (h | h) <;> exact absurd h (by decide)
  have hZ_ne0 : ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out ≠ 0 := by
    rw [foldedIidExampleLaw_eq_map,
      lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    have hpt_pos : (0 : ℝ≥0∞) < uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) {((2 : ZMod 5), 2)} := by
      rw [uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _),
        Fintype.card_prod, ZMod.card]
      exact ENNReal.div_pos one_ne_zero (by norm_num)
    have hle : uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) {((2 : ZMod 5), 2)} ≤
        ∫⁻ x, sel (x, relabelFoldedTarget π_in π_out x)
          ∂uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) := by
      calc uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) {((2 : ZMod 5), 2)}
          = ∫⁻ x, ({((2 : ZMod 5), (2 : ZMod 5))} : Set (ZMod 5 × ZMod 5)).indicator 1 x
              ∂uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) := by
            rw [lintegral_indicator_one (measurableSet_singleton _)]
        _ ≤ ∫⁻ x, sel (x, relabelFoldedTarget π_in π_out x)
              ∂uniformOn (Set.univ : Set (ZMod 5 × ZMod 5)) := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x = ((2 : ZMod 5), 2)
            · subst hx
              simp [sel, h22_not]
            · simp [Set.indicator_of_notMem, hx]
    exact ne_of_gt (lt_of_lt_of_le hpt_pos hle)
  have hZ_top : ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out ≠ ⊤ := by
    have hle1 : ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out ≤ 1 := by
      calc ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out
          ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂foldedIidExampleLaw 5 2 π_in π_out := lintegral_mono fun z => by
            dsimp only [sel]; split_ifs <;> simp
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hG₁ : GuardedSelectionBiased (foldedIidExampleLaw 5 2 π_in π_out) sel S₁ :=
    ⟨rfl, hZ_ne0, hZ_top⟩
  have hS₂ : Sampling.SelectionBiased
      (foldedIidExampleLaw 5 2 (Equiv.swap u v * π_in) π_out) sel S₂ := rfl
  obtain ⟨_, _, htv⟩ := folded_selectionBiased_blindSpot_eq π_in π_out hblind hG₁ hS₂
  exact ⟨π_in, π_out, u, v, 1, sel, S₁, S₂, hp5, hq2, huv, hblind, hG₁, hS₂, htv⟩

/-- **Concrete PAC non-vacuity witness for Task 2's `folded_withoutReplacement_pac_bound`:**
concrete prime pair `(p, q) = (17, 3)`, `ε = 1 / 2`, `δ = 1 / 2`, `n = 289 = 17²`, proving
`(1 / (1 / 2)) * log (((17! * 3!) / 2) / (1 / 2)) ≤ 289` and applying
`folded_withoutReplacement_pac_bound` directly to certify non-vacuity with PAC error bound
`≤ 1 / 2`. -/
theorem witness_folded_pac_nonvacuous :
    ∃ (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod 3))
      (S : Measure (Fin 289 → (ZMod 17 × ZMod 17) × ZMod 3)),
      Nat.Prime 17 ∧
      Nat.Prime 3 ∧
      3 < 17 ∧
      GuardedWithoutReplacement (relabelFoldedTask (p := 17) (q := 3) π_in π_out) S ∧
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        (289 : ℝ) ∧
      S {d | ∃ h ∈ foldedHypothesisClass 17 3, (∀ i, h (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
  let π_in : Equiv.Perm (ZMod 17) := 1
  let π_out : Equiv.Perm (ZMod 3) := 1
  let S : Measure (Fin 289 → (ZMod 17 × ZMod 17) × ZMod 3) :=
    foldedWithoutReplacementLaw 17 3 π_in π_out 289
  have hp17 : Nat.Prime 17 := by decide
  have hq3 : Nat.Prime 3 := by decide
  have hguard : GuardedWithoutReplacement (relabelFoldedTask (p := 17) (q := 3) π_in π_out) S :=
    foldedWithoutReplacementLaw_guarded π_in π_out (by omega) (by norm_num)
  have hfac : (Nat.factorial 17 * Nat.factorial 3) / 2 = 1067062284288000 := by decide
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt_exp :
      ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < Real.exp 51 := by
    rw [hfac]
    have hexp51 : (2 : ℝ) ^ 51 < Real.exp 51 := by
      rw [show (51 : ℝ) = ((51 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
    have hnum : ((1067062284288000 : ℕ) : ℝ) / (1 / 2 : ℝ) < (2 : ℝ) ^ 51 := by norm_num
    exact hnum.trans hexp51
  have hlog51 :
      Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < 51 := by
    have hpos : (0 : ℝ) < ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) := by
      rw [hfac]; norm_num
    have h := Real.log_lt_log hpos hlt_exp
    rwa [Real.log_exp] at h
  have hsample :
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        (289 : ℝ) := by
    linarith
  have hsample_cast :
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        ((289 : ℕ) : ℝ) := by
    simpa using hsample
  have hbound :=
    folded_withoutReplacement_pac_bound hp17 hq3 (by omega) π_in π_out hguard
      (by norm_num) (by norm_num) hsample_cast
  exact ⟨π_in, π_out, S, hp17, hq3, by omega, hguard, hsample, hbound⟩

end OpenTheory.Generative.ModArithWitnesses
