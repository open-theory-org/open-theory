import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Objects.Architecture.Sequence
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Instances.ModArith
import Foundations.LinearAlgebra.Frobenius
import Foundations.Probability.BinomialTail
import Foundations.Probability.Hypergeometric
import Foundations.Probability.TotalVariation
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.WithoutReplacement
import Theorems.Generalization.SurrogateCalibration
import Theorems.Generalization.ExpandedAssumptions
import Theorems.Limits.SymmetricLabelNoise
import Theorems.Generalization.SymmetricLabelNoise
import Theorems.Optimization.SpectralGDAndEmpiricalRidge
import Theorems.Instances.ModArith.RelabelledModAdd
import Theorems.Instances.ModArith.RelabelledModAddSampling
import Theorems.Instances.ModArith.RelabelledModAddNeural
import Theorems.Instances.ModArith.FoldedModAdd
import Theorems.Instances.ModArith.Task2TightAndNoise
import Theorems.Instances.ModArith.Architectures
import Theorems.Instances.ModArith.SOTAArchs
import Theorems.Instances.ModArith.Dynamics
import Theorems.Instances.ModArith.PredictiveDynamics
import Theorems.Instances.ModArith.Robustness
import Theorems.Instances.ModArith.ExpandedAssumptions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-! # Consolidated Non-Vacuity Witnesses & Drop-One Minimality Countermodels for Modular Arithmetic

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.Witnesses`) consolidates all modular-arithmetic
premise-matched Tier-A non-vacuity witnesses and drop-one assumption-minimality countermodels
directly onto the Stage 2/3 canonical spine (`Objects.*`, `Assumptions.Instances.ModArith`,
`Problems.{Taxonomy,Guarantees,Dominance}`, `Theorems.Instances.ModArith.*`,
`Theorems.Optimization.SpectralGDAndEmpiricalRidge`, `Theorems.Generalization.*`, and
`Theorems.Limits.SymmetricLabelNoise`) with ZERO legacy imports:

1. **Section 1 — Task-1 Exact-Threshold & Four-Regime Non-Vacuity Witnesses:**
   `witness_relabelModAdd_p17`, `witness_relabelModAdd_naive_vacuous`, `witness_relabelModAdd_p67`,
   `witness_relabel_contaminated_{recovery,breakdown}`, and
   `witness_relabel_selectionBiased_{recovery,blindSpot}`.
2. **Section 2 — Task-2 Prime-Pair, Stabilizer-Collapse & Core 6-Architecture Witnesses:**
   `witness_foldedModAdd_{5_2,7_3,17_3}` (grounded on `Objects.BatchSetup` / `foldedWitnessSetup`
   and `Setup.WellPosed`), `witness_folded_stabilizer_collapse_p5`,
   `witness_folded_{contaminated_recovery,contaminated_breakdown,selectionBiased_blindSpot,pac_nonvacuous}`,
   and `witness_modArith_all_architectures` (with 7-coordinate `Objects.Architecture.CostVector`).
3. **Section 3 — 12-Architecture & SOTA Witnesses (`SOTAArchs`):**
   `witness_sota_twelve_arch_comparison`, `witness_sota_{softmaxTransformer,glu_and_swiglu,sparseMoE,scaledResNet,circularConvNet,cayleyGNN}`,
   and `witness_circularConv_cannot_solve_arbitrary_relabel`.
4. **Section 4 — Task-2 Sharp Lower Bounds, `Θ(q / p²)` Bracket & Symmetric Label-Noise Witnesses:**
   sharp breakdown, same-observable `Θ(q / p²)` expected-risk bracket on `(293, 2)` and `(5, 2)`,
   contamination and exact-recovery separations vs. Task 1, sharp `Ω(p² / q)` and
   `Ω((p² / q) log (p / q))` lower bounds, `task1_symLabelNoise_identifiable_of_lt_one`, and
   Task 1/2 symmetric-label-noise ERM & Le Cam witnesses.
5. **Section 5 — Predictive Dynamics, Softmax Calibration & Adversarial Robustness Witnesses:**
   finite-sample empirical ridge GD on Task 1 & 2, LR / WD / init-scale 3-regime phase diagrams,
   Softmax-CE → `0-1` calibration (`SurrogateCalibration`), and certified `ℓ₂` / `√2` robustness
   brackets. *(The two superseded `[Fintype]` `ZMod 5` stability witnesses are pruned in favor of
   general measurable-space `Theorems.Generalization.StabilityTransfer` and
   `Theorems.Witnesses.Expanded`.)*
6. **Section 6 — Expanded Assumptions Witnesses (`ExpandedAssumptions`):**
   adversarial online halving & `p - 3` minimax regret on `Objects.AdvOnlineSetup`, non-IID
   `BlockIndependent` PAC & exact-recovery bounds, native `Objects.FamilySetup ℕ` phase transition,
   and `Objects.AdaptSetup` Task 1 → Task 2 transfer separation.
7. **Section 7 — Consolidated Drop-One Assumption-Minimality Countermodels (18 non-redundant):**
   covers every drop-one assumption across Task 1, Task 2, architectures, dynamics, noise,
   robustness, non-IID, scaling, and transfer. *(The redundant `cm_folded_aperiodic_drop_not_dvd`
   is dropped because `countermodel_task2_drop_coprime` strictly subsumes it.)*
8. **Section 8 — Tier-A `Witnessed`, `Problems.TheoremFamily`, and Kernel-Checked `Problems.Dominates`:**
   certifies `task1SymLabelNoiseIdentifiable_theoremFamily` strictly dominating the noiseless
   case (`η = 0`), plus explicit subsumption of drop-coprime aperiodicity and non-vacuity transfers. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Foundations.LinearAlgebra
open OpenTheory.Foundations.Probability
open OpenTheory.Foundations.Probability.Hypergeometric
open OpenTheory.Probability
open OpenTheory.Problems
open OpenTheory.Theorems.Generalization.WithoutReplacement
open OpenTheory.Theorems.Generalization.SurrogateCalibration
open OpenTheory.Theorems.Generalization.ExpandedAssumptions
open OpenTheory.Theorems.Optimization.SpectralGDAndEmpiricalRidge
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAdd
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddSampling
open OpenTheory.Theorems.Instances.ModArith.RelabelledModAddNeural
open OpenTheory.Theorems.Instances.ModArith.FoldedModAdd
open OpenTheory.Theorems.Instances.ModArith.Task2TightAndNoise
open OpenTheory.Theorems.Instances.ModArith.Architectures
open OpenTheory.Theorems.Instances.ModArith.SOTAArchs
open OpenTheory.Theorems.Instances.ModArith.Dynamics
open OpenTheory.Theorems.Instances.ModArith.PredictiveDynamics
open OpenTheory.Theorems.Instances.ModArith.Robustness
open OpenTheory.Theorems.Instances.ModArith.ExpandedAssumptions
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Witnesses

/-! ## Private Arithmetic, Primality & ERM Helpers -/

private theorem log_two_lt_one : Real.log (2 : ℝ) < 1 := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h := Real.log_lt_log (by norm_num) he
  rwa [Real.log_exp] at h

private theorem log_lt_of_lt_pow_base {x b : ℝ} {k : ℕ}
    (hx : 0 < x) (hb0 : 0 ≤ b) (hb : b < Real.exp 1) (hk : k ≠ 0) (hpow : x < b ^ k) :
    Real.log x < (k : ℝ) := by
  have hexp : b ^ k < Real.exp (k : ℝ) := by
    rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hb hb0 hk
  have h := Real.log_lt_log hx (hpow.trans hexp)
  rwa [Real.log_exp] at h

private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_2003 : Nat.Prime 2003 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by decide
private theorem prime_7 : Nat.Prime 7 := by decide
private theorem prime_5 : Nat.Prime 5 := by decide
private theorem prime_3 : Nat.Prime 3 := by decide
private theorem prime_2 : Nat.Prime 2 := by decide

private theorem exists_finiteClassERM {X Y : Type*} {n : ℕ}
    (H : Finset (X → Y)) (hH : H.Nonempty) (S : Set (X → Y))
    (hHS : ∀ f, f ∈ H ↔ f ∈ S) (loss : (X → Y) → X × Y → ℝ) :
    ∃ erm : (Fin n → X × Y) → (X → Y),
      (∀ d, erm d ∈ S) ∧
      (∀ d, ∀ h ∈ S,
        StatLean.StatisticalLearning.empRisk loss d (erm d) ≤
          StatLean.StatisticalLearning.empRisk loss d h) := by
  let erm : (Fin n → X × Y) → (X → Y) :=
    fun d => Classical.choose (H.exists_min_image (StatLean.StatisticalLearning.empRisk loss d) hH)
  have hmem : ∀ d, erm d ∈ S := fun d =>
    (hHS _).mp (Classical.choose_spec
      (H.exists_min_image (StatLean.StatisticalLearning.empRisk loss d) hH)).1
  have hmin : ∀ d, ∀ h ∈ S,
      StatLean.StatisticalLearning.empRisk loss d (erm d) ≤
        StatLean.StatisticalLearning.empRisk loss d h := fun d h hh =>
    (Classical.choose_spec
      (H.exists_min_image (StatLean.StatisticalLearning.empRisk loss d) hH)).2 h ((hHS h).mpr hh)
  exact ⟨erm, hmem, hmin⟩

private theorem mem_task1HypothesisFinset {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ZMod p) :
    f ∈ task1HypothesisFinset p ↔ f ∈ relabelHypothesisClass p := by
  simp [task1HypothesisFinset, relabelHypothesisClass, Set.mem_range]

/-! ## Section 1: Exact-Threshold & Four-Regime Non-Vacuity Witnesses (Task 1) -/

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
`iid_recovery_lower_bound_missing_symbol`):** concrete `ZMod 17`, `π = 1`, `n = 1`, and guarded
without-replacement dataset law `S` satisfying `1 ≤ (17 / 24) * log 16`. -/
theorem witness_relabelModAdd_p17 :
    ∃ (π : Equiv.Perm (ZMod 17)) (n : ℕ)
      (S : Measure (Fin n → (ZMod 17 × ZMod 17) × ZMod 17)),
      Nat.Prime 17 ∧
      17 ≤ 17 ∧
      1 ≤ n ∧
      n ≤ 17 * 17 ∧
      Sampling.GuardedWithoutReplacement (relabelTask (p := 17) π) S ∧
      Sampling.WithoutReplacement (relabelTask (p := 17) π) S ∧
      (n : ℝ) ≤ (17 : ℝ) / 24 * Real.log ((17 - 1 : ℕ) : ℝ) ∧
      (n : ℝ) ≤ (17 : ℝ) / 12 * Real.log ((17 - 1 : ℕ) : ℝ) := by
  let π : Equiv.Perm (ZMod 17) := 1
  let S : Measure (Fin 1 → (ZMod 17 × ZMod 17) × ZMod 17) :=
    (uniformOn {x : Fin 1 → ZMod 17 × ZMod 17 | Function.Injective x}).bind
      (Sampling.labelled (relabelTask (p := 17) π))
  have hcard17 : (1 : ℕ) ≤ Fintype.card (ZMod 17 × ZMod 17) := by
    rw [Fintype.card_prod, ZMod.card]; omega
  have hguard : Sampling.GuardedWithoutReplacement (relabelTask (p := 17) π) S :=
    ⟨rfl, le_rfl, hcard17⟩
  have hlog24 : ((1 : ℕ) : ℝ) ≤ (17 : ℝ) / 24 * Real.log ((17 - 1 : ℕ) : ℝ) := by
    simpa using one_le_seventeen_div_24_mul_log_16
  have hlog12 : ((1 : ℕ) : ℝ) ≤ (17 : ℝ) / 12 * Real.log ((17 - 1 : ℕ) : ℝ) := by
    have hlog_nn : 0 ≤ Real.log ((17 - 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  exact ⟨π, 1, S, prime_17, le_rfl, le_rfl, by decide, hguard, rfl, hlog24, hlog12⟩

/-- **Exact-threshold witness for `p = 2 * 3 ^ 14` (`naive_union_bound_vacuous_full_table`).** -/
theorem witness_relabelModAdd_naive_vacuous :
    ∃ (π : Equiv.Perm (ZMod (2 * 3 ^ 14)))
      (S : Measure
        (Fin ((2 * 3 ^ 14) * (2 * 3 ^ 14)) →
          (ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14)) × ZMod (2 * 3 ^ 14))),
      NeZero (2 * 3 ^ 14) ∧
      2 * 3 ^ 14 ≤ 2 * 3 ^ 14 ∧
      Sampling.GuardedWithoutReplacement (relabelTask (p := 2 * 3 ^ 14) π) S ∧
      Sampling.WithoutReplacement (relabelTask (p := 2 * 3 ^ 14) π) S ∧
      1 ≤ (Nat.card (relabelHypothesisClass (2 * 3 ^ 14)) : ℝ) *
        Real.exp (-(((2 * 3 ^ 14) * (2 * 3 ^ 14) : ℕ) : ℝ) *
          (6 / ((2 * 3 ^ 14 : ℕ) : ℝ))) := by
  have hnz : NeZero (2 * 3 ^ 14) := inferInstance
  let π : Equiv.Perm (ZMod (2 * 3 ^ 14)) := 1
  let n : ℕ := (2 * 3 ^ 14) * (2 * 3 ^ 14)
  let S : Measure (Fin n → (ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14)) × ZMod (2 * 3 ^ 14)) :=
    (uniformOn {x : Fin n → ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14) | Function.Injective x}).bind
      (Sampling.labelled (relabelTask (p := 2 * 3 ^ 14) π))
  have hn1 : 1 ≤ n := by dsimp only [n]; norm_num
  have hle_card : n ≤ Fintype.card (ZMod (2 * 3 ^ 14) × ZMod (2 * 3 ^ 14)) := by
    rw [Fintype.card_prod, ZMod.card]
  have hguard : Sampling.GuardedWithoutReplacement (relabelTask (p := 2 * 3 ^ 14) π) S :=
    ⟨rfl, hn1, hle_card⟩
  have hvac := naive_union_bound_vacuous_full_table (p := 2 * 3 ^ 14) le_rfl
  exact ⟨π, S, hnz, le_rfl, hguard, rfl, hvac⟩

/-- **Exact non-vacuity witness for Task 1's `distance_stratified_recovery_bound` at `p = 67`.** -/
theorem witness_relabelModAdd_p67 :
    ∃ (π : Equiv.Perm (ZMod 67))
      (S : Measure (Fin (67 * 67) → (ZMod 67 × ZMod 67) × ZMod 67)),
      Nat.Prime 67 ∧
      1 ≤ 67 * 67 ∧
      Sampling.GuardedWithoutReplacement (relabelTask (p := 67) π) S ∧
      Sampling.WithoutReplacement (relabelTask (p := 67) π) S ∧
      8 * (67 : ℝ) * Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) ≤ (67 * 67 : ℝ) ∧
      S {d | ∃ f ∈ relabelHypothesisClass 67, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal (1 / 10 : ℝ) := by
  let π : Equiv.Perm (ZMod 67) := 1
  let S : Measure (Fin (67 * 67) → (ZMod 67 × ZMod 67) × ZMod 67) :=
    (uniformOn {x : Fin (67 * 67) → ZMod 67 × ZMod 67 | Function.Injective x}).bind
      (Sampling.labelled (relabelTask (p := 67) π))
  have hprime67 : Nat.Prime 67 := by decide
  have h1le : 1 ≤ 67 * 67 := by decide
  have hcard67 : 67 * 67 ≤ Fintype.card (ZMod 67 × ZMod 67) := by
    rw [Fintype.card_prod, ZMod.card]
  have hguard : Sampling.GuardedWithoutReplacement (relabelTask (p := 67) π) S :=
    ⟨rfl, h1le, hcard67⟩
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog8 : Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) < (8 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.7) (k := 8) (by norm_num) (by norm_num) he27 (by omega)
      (by norm_num)
  have hsample : 8 * (67 : ℝ) * Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) ≤ (67 * 67 : ℝ) := by
    norm_num at hlog8 ⊢; linarith
  have hsample_cast :
      8 * (67 : ℝ) * Real.log (4 * (67 : ℝ) / (1 / 10 : ℝ)) ≤ ((67 * 67 : ℕ) : ℝ) := by
    norm_num at hsample ⊢; linarith
  have hbound :=
    distance_stratified_recovery_bound (p := 67) (by omega) π le_rfl (by norm_num) (by norm_num)
      (S := S) rfl hsample_cast
  exact ⟨π, S, hprime67, h1le, hguard, rfl, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 1's `contaminated_minEmpErr_recovery_bound`.** -/
theorem witness_relabel_contaminated_recovery :
    ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ)
      (Q : Measure ((ZMod 5 × ZMod 5) × ZMod 5)) (ε : ℝ≥0∞)
      (S : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 5)),
      Nat.Prime 5 ∧
      Sampling.GuardedContaminated (iidExampleLaw 5 π) Q ε S ∧
      ε ≤ ENNReal.ofReal (1 / (36 * (5 : ℝ))) ∧
      48 * (5 : ℝ) * Real.log (6 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ (n : ℝ) ∧
      S {d | ∃ f ∈ relabelHypothesisClass 5, f ≠ relabelTarget π ∧
          empErrRate d f ≤ empErrRate d (relabelTarget π)} ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let Q : Measure ((ZMod 5 × ZMod 5) × ZMod 5) := Measure.dirac ((0, 0), 0)
  let ε : ℝ≥0∞ := ENNReal.ofReal (1 / (36 * (5 : ℝ)))
  let S : Measure (Fin 1200 → (ZMod 5 × ZMod 5) × ZMod 5) :=
    StatLean.StatisticalLearning.sampleLaw ((1 - ε) • iidExampleLaw 5 π + ε • Q) 1200
  have hε_le1 : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hguard : Sampling.GuardedContaminated (iidExampleLaw 5 π) Q ε S :=
    ⟨rfl, instIsProbabilityMeasureIidExampleLaw π, inferInstance, hε_le1⟩
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog5 : Real.log (6 * (5 : ℝ) / (1 / 2 : ℝ)) < (5 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.7) (k := 5) (by norm_num) (by norm_num) he27 (by omega)
      (by norm_num)
  have hsample : 48 * (5 : ℝ) * Real.log (6 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ ((1200 : ℕ) : ℝ) := by
    norm_num at hlog5 ⊢; linarith
  have hbound :=
    contaminated_minEmpErr_recovery_bound (p := 5) (by omega) π hguard le_rfl
      (by norm_num) (by norm_num) hsample
  exact ⟨π, 1200, Q, ε, S, prime_5, hguard, le_rfl, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 1's `contaminated_breakdown_leCam_lower_bound`.** -/
theorem witness_relabel_contaminated_breakdown :
    ∃ (π : Equiv.Perm (ZMod 7)) (n : ℕ) (ε : ℝ≥0∞)
      (Q₁ Q₂ : Measure ((ZMod 7 × ZMod 7) × ZMod 7))
      (S₁ S₂ : Measure (Fin n → (ZMod 7 × ZMod 7) × ZMod 7)),
      Nat.Prime 7 ∧
      4 ≤ 7 ∧
      ENNReal.ofReal (6 / (7 : ℝ)) ≤ ε ∧
      ε ≤ 1 ∧
      Sampling.GuardedContaminated (iidExampleLaw 7 π) Q₁ ε S₁ ∧
      Sampling.GuardedContaminated (iidExampleLaw 7 (π * Equiv.swap 1 2)) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π : Equiv.Perm (ZMod 7) := 1
  let ε : ℝ≥0∞ := ENNReal.ofReal (6 / (7 : ℝ))
  have hε_hi : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv, _, _⟩ :=
    contaminated_breakdown_leCam_lower_bound (p := 7) (by omega) π 1 le_rfl hε_hi
  exact ⟨π, 1, ε, Q₁, Q₂, S₁, S₂, prime_7, by omega, le_rfl, hε_hi, hG₁, hG₂, htv⟩

/-- **Exact premise-matched witness for Task 1's `selectionBiased_recovery_bound`.** -/
theorem witness_relabel_selectionBiased_recovery :
    ∃ (π : Equiv.Perm (ZMod 5)) (n : ℕ)
      (sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞)
      (S : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 5)),
      Nat.Prime 5 ∧
      Sampling.GuardedSelectionBiased (iidExampleLaw 5 π) sel S ∧
      (∀ x : ZMod 5 × ZMod 5,
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw 5 π) ∧
      (8 * (5 : ℝ) / (1 / 2 : ℝ)) * Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ (n : ℝ) ∧
      S {d | ∃ f ∈ relabelHypothesisClass 5, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞ := fun _ => 1
  let S : Measure (Fin 300 → (ZMod 5 × ZMod 5) × ZMod 5) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ z, sel z ∂iidExampleLaw 5 π)⁻¹ • (iidExampleLaw 5 π).withDensity sel) 300
  have hZ : ∫⁻ z, sel z ∂iidExampleLaw 5 π = 1 := by simp [sel]
  have hguard : Sampling.GuardedSelectionBiased (iidExampleLaw 5 π) sel S :=
    ⟨rfl, by rw [hZ]; exact one_ne_zero, by rw [hZ]; exact ENNReal.one_ne_top⟩
  have hlow : ∀ x : ZMod 5 × ZMod 5,
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        sel (x, relabelTarget π x) / ∫⁻ z, sel z ∂iidExampleLaw 5 π := fun x => by
    rw [hZ, div_one]; exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow_lt : (4 * (5 : ℝ) / (1 / 2 : ℝ)) ^ 4 < Real.exp 15 := by
    have hexp15 : (2.718 : ℝ) ^ 15 < Real.exp 15 := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    exact (by norm_num : (4 * (5 : ℝ) / (1 / 2 : ℝ)) ^ 4 < (2.718 : ℝ) ^ 15).trans hexp15
  have hlog_lt : Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) < 15 / 4 := by
    have h := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow, Real.log_exp] at h
    norm_num at h ⊢; linarith
  have hsample :
      (8 * (5 : ℝ) / (1 / 2 : ℝ)) * Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ ((300 : ℕ) : ℝ) := by
    norm_num at hlog_lt ⊢; linarith
  have hbound :=
    selectionBiased_recovery_bound (p := 5) (by omega) π hguard (by norm_num) (by norm_num) hlow
      (by norm_num) (by norm_num) hsample
  exact ⟨π, 300, sel, S, prime_5, hguard, hlow, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 1's `selectionBiased_blindSpot_lower_bound`.** -/
theorem witness_relabel_selectionBiased_blindSpot :
    ∃ (π : Equiv.Perm (ZMod 5)) (u v : ZMod 5) (n : ℕ)
      (sel : (ZMod 5 × ZMod 5) × ZMod 5 → ℝ≥0∞)
      (S₁ S₂ : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 5)),
      5 ≤ 5 ∧
      u ≠ v ∧
      (∀ x ∈ touchSet π u ∪ touchSet π v,
        sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0) ∧
      Sampling.GuardedSelectionBiased (iidExampleLaw 5 π) sel S₁ ∧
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
      sel (x, relabelTarget π x) = 0 ∧ sel (x, relabelTarget (Equiv.swap u v * π) x) = 0 := fun x hx =>
    ⟨ite_eq_left_iff.mpr fun h => absurd hx h, ite_eq_left_iff.mpr fun h => absurd hx h⟩
  have h00_not : ((0 : ZMod 5), (0 : ZMod 5)) ∉ B := by
    intro hmem
    simp only [B, Finset.mem_union, touchSet, Finset.mem_filter, Finset.mem_univ, true_and,
      relabelTarget_one, addTarget, add_zero, u, v, π] at hmem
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
            · subst hx; simp [sel, h00_not]
            · simp [Set.indicator_of_notMem, hx]
    exact ne_of_gt (lt_of_lt_of_le hpt_pos hle)
  have hZ_top : ∫⁻ z, sel z ∂iidExampleLaw 5 π ≠ ⊤ := by
    have hle1 : ∫⁻ z, sel z ∂iidExampleLaw 5 π ≤ 1 := by
      calc ∫⁻ z, sel z ∂iidExampleLaw 5 π
          ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂iidExampleLaw 5 π := lintegral_mono fun z => by
            dsimp only [sel]; split_ifs <;> simp
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hG₁ : Sampling.GuardedSelectionBiased (iidExampleLaw 5 π) sel S₁ := ⟨rfl, hZ_ne0, hZ_top⟩
  have hS₂ : Sampling.SelectionBiased (iidExampleLaw 5 (Equiv.swap u v * π)) sel S₂ := rfl
  obtain ⟨_, _, htv⟩ := selectionBiased_blindSpot_eq π hblind hG₁ hS₂
  exact ⟨π, u, v, 1, sel, S₁, S₂, le_rfl, huv, hblind, hG₁, hS₂, htv⟩

/-! ## Section 2: Task-2 Prime-Pair, Stabilizer-Collapse & Core 6-Architecture Witnesses -/

private theorem witness_foldedModAdd_of_prime_lt (p q : ℕ) [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    ∃ (Q : Measure ((ZMod p × ZMod p) × ZMod q))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q)),
      Nat.Prime p ∧
      Nat.Prime q ∧
      q < p ∧
      (foldedWitnessSetup p q 1 1 1).WellPosed ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := p) (qMod := q) 1 1)
        (foldedWitnessSetup p q 1 1 1).sampling ∧
      Sampling.GuardedContaminated (foldedWitnessSetup p q 1 1 1).world.dataLaw Q (1 / 100 : ℝ≥0∞) S_cont ∧
      Sampling.GuardedSelectionBiased (foldedWitnessSetup p q 1 1 1).world.dataLaw (fun _ => 1) S_sel ∧
      Sampling.IID (foldedWitnessSetup p q 1 1 1).world.dataLaw S_iid := by
  let s := foldedWitnessSetup p q 1 1 1
  have h1lepp : 1 ≤ p * p := by have hp2 : 2 ≤ p := hp.two_le; nlinarith
  have hwp : s.WellPosed := foldedWitnessSetup_wellPosed p q 1 1 le_rfl h1lepp
  have hwor : Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := p) (qMod := q) 1 1) s.sampling :=
    foldedWitnessSetup_guardedWithoutReplacement p q 1 1 le_rfl h1lepp
  have hlaw_prob : IsProbabilityMeasure s.world.dataLaw := by
    change IsProbabilityMeasure (foldedIidExampleLaw p q 1 1)
    exact instIsProbabilityMeasureFoldedIidExampleLaw 1 1
  let Q : Measure ((ZMod p × ZMod p) × ZMod q) := Measure.dirac ((0, 0), 0)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have heps : (1 / 100 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  let S_cont : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q) :=
    StatLean.StatisticalLearning.sampleLaw
      ((1 - (1 / 100 : ℝ≥0∞)) • s.world.dataLaw + (1 / 100 : ℝ≥0∞) • Q) 1
  have hcont : Sampling.GuardedContaminated s.world.dataLaw Q (1 / 100 : ℝ≥0∞) S_cont :=
    ⟨rfl, hlaw_prob, hQ_prob, heps⟩
  let S_sel : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q) :=
    StatLean.StatisticalLearning.sampleLaw
      ((∫⁻ _z, (1 : ℝ≥0∞) ∂s.world.dataLaw)⁻¹ • s.world.dataLaw.withDensity (fun _ => 1)) 1
  have hint1 : ∫⁻ _z, (1 : ℝ≥0∞) ∂s.world.dataLaw = 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  have hsel : Sampling.GuardedSelectionBiased s.world.dataLaw (fun _ => 1) S_sel :=
    ⟨rfl, by rw [hint1]; exact one_ne_zero, by rw [hint1]; exact ENNReal.one_ne_top⟩
  let S_iid : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q) :=
    StatLean.StatisticalLearning.sampleLaw s.world.dataLaw 1
  exact ⟨Q, S_cont, S_sel, S_iid, hp, hq, hqp, hwp, hwor, hcont, hsel, rfl⟩

/-- **Concrete Task-2 non-vacuity witness for `(p, q) = (5, 2)` on `Objects.BatchSetup`.** -/
theorem witness_foldedModAdd_5_2 :
    ∃ (Q : Measure ((ZMod 5 × ZMod 5) × ZMod 2))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ 2 < 5 ∧
      (foldedWitnessSetup 5 2 1 1 1).WellPosed ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 5) (qMod := 2) 1 1)
        (foldedWitnessSetup 5 2 1 1 1).sampling ∧
      Sampling.GuardedContaminated (foldedWitnessSetup 5 2 1 1 1).world.dataLaw Q (1 / 100 : ℝ≥0∞) S_cont ∧
      Sampling.GuardedSelectionBiased (foldedWitnessSetup 5 2 1 1 1).world.dataLaw (fun _ => 1) S_sel ∧
      Sampling.IID (foldedWitnessSetup 5 2 1 1 1).world.dataLaw S_iid := by
  have hp : Nat.Prime 5 := prime_5
  have hq : Nat.Prime 2 := prime_2
  have hlt : 2 < 5 := by omega
  obtain ⟨Q, S_cont, S_sel, S_iid, h⟩ := witness_foldedModAdd_of_prime_lt 5 2 hp hq hlt
  exact ⟨Q, S_cont, S_sel, S_iid, h⟩

/-- **Concrete Task-2 non-vacuity witness for `(p, q) = (7, 3)` on `Objects.BatchSetup`.** -/
theorem witness_foldedModAdd_7_3 :
    ∃ (Q : Measure ((ZMod 7 × ZMod 7) × ZMod 3))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod 7 × ZMod 7) × ZMod 3)),
      Nat.Prime 7 ∧ Nat.Prime 3 ∧ 3 < 7 ∧
      (foldedWitnessSetup 7 3 1 1 1).WellPosed ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 7) (qMod := 3) 1 1)
        (foldedWitnessSetup 7 3 1 1 1).sampling ∧
      Sampling.GuardedContaminated (foldedWitnessSetup 7 3 1 1 1).world.dataLaw Q (1 / 100 : ℝ≥0∞) S_cont ∧
      Sampling.GuardedSelectionBiased (foldedWitnessSetup 7 3 1 1 1).world.dataLaw (fun _ => 1) S_sel ∧
      Sampling.IID (foldedWitnessSetup 7 3 1 1 1).world.dataLaw S_iid := by
  have hp : Nat.Prime 7 := prime_7
  have hq : Nat.Prime 3 := prime_3
  have hlt : 3 < 7 := by omega
  obtain ⟨Q, S_cont, S_sel, S_iid, h⟩ := witness_foldedModAdd_of_prime_lt 7 3 hp hq hlt
  exact ⟨Q, S_cont, S_sel, S_iid, h⟩

/-- **Concrete Task-2 non-vacuity witness for `(p, q) = (17, 3)` on `Objects.BatchSetup`.** -/
theorem witness_foldedModAdd_17_3 :
    ∃ (Q : Measure ((ZMod 17 × ZMod 17) × ZMod 3))
      (S_cont S_sel S_iid : Measure (Fin 1 → (ZMod 17 × ZMod 17) × ZMod 3)),
      Nat.Prime 17 ∧ Nat.Prime 3 ∧ 3 < 17 ∧
      (foldedWitnessSetup 17 3 1 1 1).WellPosed ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 17) (qMod := 3) 1 1)
        (foldedWitnessSetup 17 3 1 1 1).sampling ∧
      Sampling.GuardedContaminated (foldedWitnessSetup 17 3 1 1 1).world.dataLaw Q (1 / 100 : ℝ≥0∞) S_cont ∧
      Sampling.GuardedSelectionBiased (foldedWitnessSetup 17 3 1 1 1).world.dataLaw (fun _ => 1) S_sel ∧
      Sampling.IID (foldedWitnessSetup 17 3 1 1 1).world.dataLaw S_iid := by
  have hp : Nat.Prime 17 := prime_17
  have hq : Nat.Prime 3 := prime_3
  have hlt : 3 < 17 := by omega
  obtain ⟨Q, S_cont, S_sel, S_iid, h⟩ := witness_foldedModAdd_of_prime_lt 17 3 hp hq hlt
  exact ⟨Q, S_cont, S_sel, S_iid, h⟩

/-- Exact definitional alignment between `Architectures.relabelFoldTarget` and
`Assumptions.Instances.ModArith.relabelFoldedTarget`. -/
theorem relabelFoldTarget_eq_relabelFoldedTarget {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (a b : ZMod p) :
    relabelFoldTarget p q π_in π_out (a, b) = relabelFoldedTarget π_in π_out (a, b) := by
  rw [relabelFoldTarget_eq]; rfl

/-- Exact Task-2 stabilizer collapse witness at `(p, q) = (5, 2)`: the non-identity order-2 seam
reflection `(seamFlipIn 5, seamFlipOut 5 2)` fixes `foldedTarget 5 2`, and the Task-2 stabilizer
has cardinality `2 < 4 = |relabelTargetStabilizer 5|`. -/
theorem witness_folded_stabilizer_collapse_p5 :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ 2 < 5 ∧ 5 ≤ 5 ∧
      relabelFoldedTarget π_in π_out = foldedTarget 5 2 ∧
      Fintype.card {pair : Equiv.Perm (ZMod 5) × Equiv.Perm (ZMod 2) //
          relabelFoldedTarget pair.1 pair.2 = foldedTarget 5 2} <
        Fintype.card (relabelTargetStabilizer 5) := by
  have hodd5 : Odd 5 := ⟨2, by omega⟩
  have hstab : relabelFoldedTarget (seamFlipIn 5) (seamFlipOut 5 2) = foldedTarget 5 2 :=
    relabelFoldedTarget_seamFlip 5 2 hodd5
  have hcard_t2 : Fintype.card {pair : Equiv.Perm (ZMod 5) × Equiv.Perm (ZMod 2) //
      relabelFoldedTarget pair.1 pair.2 = foldedTarget 5 2} = 2 := by
    have hset : (Finset.univ.filter (fun pair : Equiv.Perm (ZMod 5) × Equiv.Perm (ZMod 2) =>
        relabelFoldedTarget pair.1 pair.2 = foldedTarget 5 2)) =
        {(1, 1), (seamFlipIn 5, seamFlipOut 5 2)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact relabelFoldedTarget_eq_self_iff 5 2 prime_5 prime_2 (by omega) a b
    have hne : ((1 : Equiv.Perm (ZMod 5)), (1 : Equiv.Perm (ZMod 2))) ≠
        (seamFlipIn 5, seamFlipOut 5 2) := fun h =>
      seamFlipIn_ne_one 5 (by omega) (Prod.mk.inj h).1.symm
    rw [Fintype.card_subtype, hset, Finset.card_pair hne]
  have hcard_t1 : Fintype.card (relabelTargetStabilizer 5) = 4 := by
    rw [Fintype.card_congr (stabilizerEquivUnits 5).toEquiv, ZMod.card_units_eq_totient]
    decide
  exact ⟨seamFlipIn 5, seamFlipOut 5 2, prime_5, prime_2, by omega, le_rfl, hstab, by omega⟩

/-- **Exact premise-matched witness for Task 2's `folded_contaminated_minEmpErr_recovery_bound`.** -/
theorem witness_folded_contaminated_recovery :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ)
      (Q : Measure ((ZMod 5 × ZMod 5) × ZMod 2)) (ε : ℝ≥0∞)
      (S : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ 2 < 5 ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw 5 2 π_in π_out) Q ε S ∧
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
  have hε_le1 : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hε_le : ε ≤ ENNReal.ofReal ((1 / 2 : ℝ) / 6) := ENNReal.ofReal_le_ofReal (by norm_num)
  have hguard : Sampling.GuardedContaminated (foldedIidExampleLaw 5 2 π_in π_out) Q ε S :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out, inferInstance, hε_le1⟩
  have hfac : (Nat.factorial 5 * Nat.factorial 2) / 2 = 120 := by decide
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog9 :
      Real.log (2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < (9 : ℕ) := by
    rw [hfac]
    exact log_lt_of_lt_pow_base (b := 2) (k := 9) (by norm_num) (by norm_num) he2 (by omega)
      (by norm_num)
  have hsample :
      (18 / (1 / 2 : ℝ)) *
        Real.log (2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        ((500 : ℕ) : ℝ) := by
    norm_num at hlog9 ⊢; linarith
  have hbound :=
    folded_contaminated_minEmpErr_recovery_bound prime_5 prime_2 (by omega) π_in π_out hguard
      (by norm_num) hε_le (by norm_num) (by norm_num) hsample
  exact ⟨π_in, π_out, 500, Q, ε, S, prime_5, prime_2, by omega, hguard, hε_le, hsample, hbound⟩

/-- **Exact premise-matched witness for Task 2's `folded_contaminated_breakdown_leCam_lower_bound`.** -/
theorem witness_folded_contaminated_breakdown :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ) (ε : ℝ≥0∞)
      (Q₁ Q₂ : Measure ((ZMod 5 × ZMod 5) × ZMod 2))
      (S₁ S₂ : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ 2 < 5 ∧
      ENNReal.ofReal (4 / (5 : ℝ)) ≤ ε ∧
      ε ≤ 1 ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw 5 2 π_in π_out) Q₁ ε S₁ ∧
      Sampling.GuardedContaminated
        (foldedIidExampleLaw 5 2 (Equiv.swap (0 : ZMod 5) 1 * π_in) π_out) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let ε : ℝ≥0∞ := ENNReal.ofReal (4 / (5 : ℝ))
  have hε_hi : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv, _, _⟩ :=
    folded_contaminated_breakdown_leCam_lower_bound prime_5 prime_2 (by omega) le_rfl π_in π_out 1
      le_rfl hε_hi
  exact ⟨π_in, π_out, 1, ε, Q₁, Q₂, S₁, S₂, prime_5, prime_2, by omega, le_rfl, hε_hi, hG₁, hG₂, htv⟩

/-- **Exact premise-matched witness for Task 2's `folded_selectionBiased_blindSpot_lower_bound`.** -/
theorem witness_folded_selectionBiased_blindSpot :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (u v : ZMod 5) (n : ℕ)
      (sel : (ZMod 5 × ZMod 5) × ZMod 2 → ℝ≥0∞)
      (S₁ S₂ : Measure (Fin n → (ZMod 5 × ZMod 5) × ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ u ≠ v ∧
      (∀ x ∈ inputTouchSet u ∪ inputTouchSet v,
        sel (x, relabelFoldedTarget π_in π_out x) = 0 ∧
        sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0) ∧
      Sampling.GuardedSelectionBiased (foldedIidExampleLaw 5 2 π_in π_out) sel S₁ ∧
      Sampling.SelectionBiased
        (foldedIidExampleLaw 5 2 (Equiv.swap u v * π_in) π_out) sel S₂ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let u : ZMod 5 := 0
  let v : ZMod 5 := 1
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
      sel (x, relabelFoldedTarget (Equiv.swap u v * π_in) π_out x) = 0 := fun x hx =>
    ⟨ite_eq_left_iff.mpr fun h => absurd hx h, ite_eq_left_iff.mpr fun h => absurd hx h⟩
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
            · subst hx; simp [sel, h22_not]
            · simp [Set.indicator_of_notMem, hx]
    exact ne_of_gt (lt_of_lt_of_le hpt_pos hle)
  have hZ_top : ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out ≠ ⊤ := by
    have hle1 : ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out ≤ 1 := by
      calc ∫⁻ z, sel z ∂foldedIidExampleLaw 5 2 π_in π_out
          ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂foldedIidExampleLaw 5 2 π_in π_out := lintegral_mono fun z => by
            dsimp only [sel]; split_ifs <;> simp
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hG₁ : Sampling.GuardedSelectionBiased (foldedIidExampleLaw 5 2 π_in π_out) sel S₁ :=
    ⟨rfl, hZ_ne0, hZ_top⟩
  have hS₂ : Sampling.SelectionBiased
      (foldedIidExampleLaw 5 2 (Equiv.swap u v * π_in) π_out) sel S₂ := rfl
  obtain ⟨_, _, htv⟩ := folded_selectionBiased_blindSpot_eq π_in π_out hblind hG₁ hS₂
  exact ⟨π_in, π_out, u, v, 1, sel, S₁, S₂, prime_5, prime_2, huv, hblind, hG₁, hS₂, htv⟩

/-- **Concrete PAC non-vacuity witness for Task 2's `folded_withoutReplacement_pac_bound`.** -/
theorem witness_folded_pac_nonvacuous :
    ∃ (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod 3))
      (S : Measure (Fin 289 → (ZMod 17 × ZMod 17) × ZMod 3)),
      Nat.Prime 17 ∧ Nat.Prime 3 ∧ 3 < 17 ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 17) (qMod := 3) π_in π_out) S ∧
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
  have hguard : Sampling.GuardedWithoutReplacement
      (relabelFoldedTask (p := 17) (qMod := 3) π_in π_out) S :=
    foldedWithoutReplacementLaw_guarded π_in π_out (by omega) (by norm_num)
  have hfac : (Nat.factorial 17 * Nat.factorial 3) / 2 = 1067062284288000 := by decide
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog51 :
      Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < (51 : ℕ) := by
    rw [hfac]
    exact log_lt_of_lt_pow_base (b := 2) (k := 51) (by norm_num) (by norm_num) he2 (by omega)
      (by norm_num)
  have hsample :
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        (289 : ℝ) := by
    norm_num at hlog51 ⊢; linarith
  have hsample_cast :
      (1 / (1 / 2 : ℝ)) *
        Real.log ((((Nat.factorial 17 * Nat.factorial 3) / 2 : ℕ) : ℝ) / (1 / 2 : ℝ)) ≤
        ((289 : ℕ) : ℝ) := by
    simpa using hsample
  have hbound :=
    folded_withoutReplacement_pac_bound prime_17 prime_3 (by omega) π_in π_out hguard
      (by norm_num) (by norm_num) hsample_cast
  exact ⟨π_in, π_out, S, prime_17, prime_3, by omega, hguard, hsample, hbound⟩

/-- A 7-coordinate `Objects.Architecture.CostVector` has strictly positive, finite parameters,
active parameters, total FLOPs, active FLOPs, memory, and latency (with finite query budget). -/
def PositiveFiniteCost (c : CostVector) : Prop :=
  0 < c.params ∧ c.params < ⊤ ∧
  0 < c.activeParams ∧ c.activeParams < ⊤ ∧
  0 < c.totalFlops ∧ c.totalFlops < ⊤ ∧
  0 < c.activeFlops ∧ c.activeFlops < ⊤ ∧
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

private theorem positiveFiniteCost_dense {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    PositiveFiniteCost (CostVector.dense (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) 0) :=
  ⟨Nat.cast_pos.mpr ha, ENNReal.natCast_lt_top a,
   Nat.cast_pos.mpr ha, ENNReal.natCast_lt_top a,
   Nat.cast_pos.mpr hb, ENNReal.natCast_lt_top b,
   Nat.cast_pos.mpr hb, ENNReal.natCast_lt_top b,
   Nat.cast_pos.mpr hc, ENNReal.natCast_lt_top c,
   Nat.cast_pos.mpr hd, ENNReal.natCast_lt_top d, ENNReal.zero_lt_top⟩

private theorem positiveFiniteCost_add {c₁ c₂ : CostVector}
    (h₁ : PositiveFiniteCost c₁) (h₂ : PositiveFiniteCost c₂) :
    PositiveFiniteCost (c₁ + c₂) :=
  ⟨lt_of_lt_of_le h₁.1 le_self_add, ENNReal.add_lt_top.mpr ⟨h₁.2.1, h₂.2.1⟩,
   lt_of_lt_of_le h₁.2.2.1 le_self_add, ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.1, h₂.2.2.2.1⟩,
   lt_of_lt_of_le h₁.2.2.2.2.1 le_self_add, ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1⟩,
   lt_of_lt_of_le h₁.2.2.2.2.2.2.1 le_self_add,
   ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.1⟩,
   lt_of_lt_of_le h₁.2.2.2.2.2.2.2.2.1 le_self_add,
   ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.2.2.1⟩,
   lt_of_lt_of_le h₁.2.2.2.2.2.2.2.2.2.2.1 le_self_add,
   ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ENNReal.add_lt_top.mpr ⟨h₁.2.2.2.2.2.2.2.2.2.2.2.2, h₂.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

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
instantiates `QuadMLP`, `DeepReLUMLP`, `OneLayerAttention`, `DepthLTransformer`, `SelectiveSSM`,
and `LTISSM` on both tasks with exact zero error and positive finite 7-coordinate `CostVector`s. -/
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
    unfold foldModHeadCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_qmlp : PositiveFiniteCost (quadMLPCost 5 (4 * 5)) := by
    unfold quadMLPCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_rmlp : PositiveFiniteCost (deepReLUMLPCost 5 2 (2 * 5)) := by
    unfold deepReLUMLPCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_attn : PositiveFiniteCost (oneLayerAttnCost 5 (2 * 5) (2 * 5) 2 1) := by
    unfold oneLayerAttnCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_trans : PositiveFiniteCost (depthLTransformerCost 5 2 (2 * 5) (4 * 5) 2 1) := by
    unfold depthLTransformerCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_sssm : PositiveFiniteCost (selectiveSSMCost 5 (2 * 5)) := by
    unfold selectiveSSMCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_lssm : PositiveFiniteCost (ltiSSMCost 5 (2 * 5) (3 * 5)) := by
    unfold ltiSSMCost; exact positiveFiniteCost_dense (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨π_in, π_out, fourierQuadMLP π_in, constructDeepReLUMLP 2 (2 * 5) π_in,
    fourierOneLayerAttn π_in, fourierDepthLTransformer 2 (2 * 5) π_in,
    fourierSelectiveSSM π_in, fourierLTISSM π_in,
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (quadMLP_exact_logits (p := 5) π_in) _ hc_qmlp hhead,
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 1 zero_lt_one
      (fun a b c => by simpa [oneHot] using
        deepReLUMLP_exact_logits (p := 5) (L := 2) (m := 2 * 5) le_rfl le_rfl π_in a b c) _
      hc_rmlp hhead,
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (transformer_exact_logits (p := 5) π_in) _ hc_attn hhead,
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (depthL_transformer_exact_logits (p := 5) (L := 2) (d := 2 * 5) (by omega) le_rfl π_in) _
      hc_trans hhead,
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (selectiveSSM_exact_logits (p := 5) π_in) _ hc_sssm hhead,
    exactBothTasksWithCost_of_exact_logits π_in π_out _ 5 h5pos
      (ltiSSM_exact_logits (p := 5) π_in) _ hc_lssm hhead⟩

/-! ## Section 3: 12-Architecture & SOTA Witnesses (`SOTAArchs`) -/

/-- Exact verbatim parameter & active-FLOP cost ordering across all 12 modular-arithmetic
architectures (`Objects.Architecture.CostVector` fields `.params` and `.activeFlops`). -/
def TwelveArchCostOrder (p : ℕ) [NeZero p] : Prop :=
  ((circConvNetCost p).params < (gluNetCost p (2 * p)).params) ∧
  ((gluNetCost p (2 * p)).params < (selectiveSSMCost p (2 * p)).params) ∧
  ((selectiveSSMCost p (2 * p)).params < (quadMLPCost p (4 * p)).params) ∧
  ((quadMLPCost p (4 * p)).params = (cayleyGNNCost p (2 * p)).params) ∧
  ((quadMLPCost p (4 * p)).params < (swiGLUNetCost p (4 * p)).params) ∧
  ((swiGLUNetCost p (4 * p)).params < (ltiSSMCost p (2 * p) (3 * p)).params) ∧
  ((ltiSSMCost p (2 * p) (3 * p)).params < (scaledResNetCost p 1 (4 * p) (2 * p)).params) ∧
  ((scaledResNetCost p 1 (4 * p) (2 * p)).params <
    (oneLayerAttnCost p (2 * p) (2 * p) 2 1).params) ∧
  ((oneLayerAttnCost p (2 * p) (2 * p) 2 1).params <
    (softmaxTransformerCost p (2 * p) (2 * p)).params) ∧
  (16 ≤ p → (softmaxTransformerCost p (2 * p) (2 * p)).params <
    (sparseMoECost p p p 1).params) ∧
  ((circConvNetCost p).activeFlops < (sparseMoECost p p p 1).activeFlops) ∧
  ((sparseMoECost p p p 1).activeFlops < (gluNetCost p (2 * p)).activeFlops) ∧
  ((gluNetCost p (2 * p)).activeFlops < (quadMLPCost p (4 * p)).activeFlops)

/-- Exact zero-error classification on BOTH Task 1 and Task 2 for any logit function. -/
def ExactBothTasksLogits {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (logits : ZMod p × ZMod p → ZMod p → ℝ) : Prop :=
  (∀ a b c : ZMod p, c ≠ relabelTarget π_in (a, b) →
    logits (a, b) c < logits (a, b) (relabelTarget π_in (a, b))) ∧
  (∀ a b : ZMod p, ∀ y : ZMod q, y ≠ relabelFoldedTarget π_in π_out (a, b) →
    foldModHead p q π_in π_out (logits (a, b)) y <
      foldModHead p q π_in π_out (logits (a, b)) (relabelFoldedTarget π_in π_out (a, b)))

private theorem exactBothTasksLogits_of_scaled {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (logits : ZMod p × ZMod p → ZMod p → ℝ) (α : ℝ) (hα : 0 < α)
    (h1 : ∀ a b c : ZMod p, logits (a, b) c = if c = relabelTarget π_in (a, b) then α else 0)
    (h2 : ∀ a b : ZMod p, ∀ y : ZMod q,
      foldModHead p q π_in π_out (logits (a, b)) y =
        if y = relabelFoldedTarget π_in π_out (a, b) then α else 0) :
    ExactBothTasksLogits π_in π_out logits := by
  refine ⟨?_, ?_⟩
  · intro a b c hc
    rw [h1 a b c, h1 a b (relabelTarget π_in (a, b))]; simp [hc, hα]
  · intro a b y hy
    rw [h2 a b y, h2 a b (relabelFoldedTarget π_in π_out (a, b))]; simp [hy, hα]

/-- Exact Task-1 & Task-2 strict argmax logits across all 7 SOTA architecture instances. -/
def SixNewSOTAExactBothTasks {p q L : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    (smt : SoftmaxTransformer p (2 * p) (2 * p))
    (glu : GLUNet p (2 * p))
    (swi : SwiGLUNet p (4 * p))
    (moe : SparseMoE p p p)
    (res : ScaledResNet p L (4 * p) (2 * p))
    (cnn : CircularConvNet p)
    (gnn : CayleyGNN p (2 * p)) : Prop :=
  ExactBothTasksLogits (p := p) (q := q) π_in π_out (smtLogits smt) ∧
  ExactBothTasksLogits (p := p) (q := q) π_in π_out (gluLogits glu) ∧
  ExactBothTasksLogits (p := p) (q := q) π_in π_out (swiGLULogits swi) ∧
  ExactBothTasksLogits (p := p) (q := q) π_in π_out (sparseMoELogits moe) ∧
  ExactBothTasksLogits (p := p) (q := q) π_in π_out (scaledResNetLogits res) ∧
  ExactBothTasksLogits (p := p) (q := q) 1 1 (circConvNetLogits cnn) ∧
  ExactBothTasksLogits (p := p) (q := q) π_in π_out (cayleyGNNLogits gnn)

/-- **Unified 12-Architecture Witness (`p = 17, q = 2, L = 2`):** certifies the exact
parameter/active-FLOP hierarchy (including `SparseMoE` `O(p³)` crossover at `16 ≤ 17`) and exact
Task 1 & Task 2 expressivity across all 7 new SOTA architectures. -/
theorem witness_sota_twelve_arch_comparison :
    ∃ (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod 2))
      (smt : SoftmaxTransformer 17 (2 * 17) (2 * 17))
      (glu : GLUNet 17 (2 * 17))
      (swi : SwiGLUNet 17 (4 * 17))
      (moe : SparseMoE 17 17 17)
      (res : ScaledResNet 17 2 (4 * 17) (2 * 17))
      (cnn : CircularConvNet 17)
      (gnn : CayleyGNN 17 (2 * 17)),
      TwelveArchCostOrder 17 ∧
      (softmaxTransformerCost 17 (2 * 17) (2 * 17)).params <
        (sparseMoECost 17 17 17 1).params ∧
      SixNewSOTAExactBothTasks π_in π_out smt glu swi moe res cnn gnn := by
  let π_in : Equiv.Perm (ZMod 17) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have hcmp := sota_twelve_arch_comparison (p := 17) (by omega)
  have hfl := sota_twelve_arch_flops_and_moe_crossover (p := 17) (by omega)
  have hbr := scaledResNet_depth1_param_bracket (p := 17) (by omega)
  have hord : TwelveArchCostOrder 17 :=
    ⟨hcmp.1, hcmp.2.1, hcmp.2.2.1, hcmp.2.2.2.1, hfl.1, hfl.2.1,
     hbr.1, hbr.2, hcmp.2.2.2.2.2.2.2,
     hfl.2.2.1, hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2⟩
  have hmoe_cross : (softmaxTransformerCost 17 (2 * 17) (2 * 17)).params <
      (sparseMoECost 17 17 17 1).params := hfl.2.2.1 (by omega)
  have h17pos : (0 : ℝ) < (17 : ℝ) := by norm_num
  exact ⟨π_in, π_out,
    fourierSoftmaxTransformer π_in, fourierGLUNet π_in, fourierSwiGLUNet π_in 1,
    tokenRoutedMoE π_in, fourierScaledResNet 2 π_in, canonicalConvNet 17,
    fourierCayleyGNN π_in, hord, hmoe_cross,
    ⟨exactBothTasksLogits_of_scaled π_in π_out _ 17 h17pos
        (fun a b c => (sota_six_new_archs_exact_task1 (L := 2) (by omega) π_in a b c).1)
        (fun a b y => (sota_six_new_archs_exact_task2 (L := 2) (by omega) π_in π_out a b y).1),
     exactBothTasksLogits_of_scaled π_in π_out _ 17 h17pos
        (fun a b c => (sota_six_new_archs_exact_task1 (L := 2) (by omega) π_in a b c).2.1)
        (fun a b y => (sota_six_new_archs_exact_task2 (L := 2) (by omega) π_in π_out a b y).2.1),
     exactBothTasksLogits_of_scaled π_in π_out _ 17 h17pos
        (fun a b c => (sota_six_new_archs_exact_task1 (L := 2) (by omega) π_in a b c).2.2.1)
        (fun a b y => (sota_six_new_archs_exact_task2 (L := 2) (by omega) π_in π_out a b y).2.2.1),
     exactBothTasksLogits_of_scaled π_in π_out _ 1 zero_lt_one
        (fun a b c => (sota_six_new_archs_exact_task1 (L := 2) (by omega) π_in a b c).2.2.2.1)
        (fun a b y => (sota_six_new_archs_exact_task2 (L := 2) (by omega) π_in π_out a b y).2.2.2.1),
     exactBothTasksLogits_of_scaled π_in π_out _ 17 h17pos
        (fun a b c => (sota_six_new_archs_exact_task1 (L := 2) (by omega) π_in a b c).2.2.2.2.1)
        (fun a b y => (sota_six_new_archs_exact_task2 (L := 2) (by omega) π_in π_out a b y).2.2.2.2.1),
     exactBothTasksLogits_of_scaled (p := 17) (q := 2) 1 1 _ 1 zero_lt_one
        (fun a b c => by rw [circularConvNet_exact_task1, relabelTarget_one])
        (fun a b y => by rw [circularConvNet_exact_task2, relabelFoldedTarget_one]),
     exactBothTasksLogits_of_scaled π_in π_out _ 17 h17pos
        (fun a b c => (sota_six_new_archs_exact_task1 (L := 2) (by omega) π_in a b c).2.2.2.2.2.2)
        (fun a b y => (sota_six_new_archs_exact_task2 (L := 2) (by omega) π_in π_out a b y).2.2.2.2.2.2)⟩⟩

/-- **Exact Premise-Matched Witness for `SoftmaxTransformer` (RoPE + Genuine `Real.exp` Softmax).** -/
theorem witness_sota_softmaxTransformer :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (θ : SoftmaxTransformer 5 (2 * 5) (2 * 5)),
      (∑ j : Fin 2, softmaxAttnWeight θ.β (smtAttnScore θ (0, 0)) j = 1) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ u : Fin 2 → ℝ,
        (ropeRotate2D θ₁ u 0) ^ 2 + (ropeRotate2D θ₁ u 1) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 ∧
        ropeRotate2D θ₁ (ropeRotate2D θ₂ u) = ropeRotate2D (θ₁ + θ₂) u) ∧
      smtHidden θ = fourierFeatureMap π_in ∧
      (∀ a b c : ZMod 5, smtLogits θ (a, b) c = if c = relabelTarget π_in (a, b) then (5 : ℝ) else 0) ∧
      (∀ a b : ZMod 5, ∀ y : ZMod 2,
        foldModHead 5 2 π_in π_out (smtLogits θ (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (5 : ℝ) else 0) ∧
      (softmaxTransformerCost 5 (2 * 5) (2 * 5)).params = ((32 * 5 * 5 + 5 + 1 : ℕ) : ℝ≥0∞) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let θ := fourierSoftmaxTransformer π_in
  exact ⟨π_in, π_out, θ, (softmaxAttn_weights_prob θ.β (smtAttnScore θ (0, 0))).2,
    fun θ₁ θ₂ u => ⟨(ropeRotate2D_orthogonal_and_relative θ₁ θ₂ u u).1,
      (ropeRotate2D_orthogonal_and_relative θ₁ θ₂ u u).2.1⟩,
    softmaxTransformer_internal_fourier_rep π_in,
    softmaxTransformer_exact_task1 π_in,
    softmaxTransformer_exact_task2 π_in π_out,
    (softmaxTransformer_cost π_in).1⟩

/-- **Exact Premise-Matched Witness for `GLUNet` & `SwiGLUNet`.** -/
theorem witness_sota_glu_and_swiglu :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (θ_glu : GLUNet 5 (2 * 5)) (θ_swi : SwiGLUNet 5 (4 * 5)),
      (gluNetCost 5 (2 * 5)).params * 2 = (quadMLPCost 5 (4 * 5)).params ∧
      (gluNetCost 5 (2 * 5)).params < (quadMLPCost 5 (4 * 5)).params ∧
      (∀ a b c : ZMod 5, gluLogits θ_glu (a, b) c =
        if c = relabelTarget π_in (a, b) then (5 : ℝ) else 0) ∧
      (∀ a b : ZMod 5, ∀ y : ZMod 2,
        foldModHead 5 2 π_in π_out (gluLogits θ_glu (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (5 : ℝ) else 0) ∧
      (∀ a b c : ZMod 5, swiGLULogits θ_swi (a, b) c =
        if c = relabelTarget π_in (a, b) then (5 : ℝ) else 0) ∧
      (∀ a b : ZMod 5, ∀ y : ZMod 2,
        foldModHead 5 2 π_in π_out (swiGLULogits θ_swi (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (5 : ℝ) else 0) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have hhalf := gluNet_half_width_of_quadMLP π_in
  exact ⟨π_in, π_out, fourierGLUNet π_in, fourierSwiGLUNet π_in 1,
    hhalf.2.1, hhalf.2.2.2.1, gluNet_exact_task1 π_in, gluNet_exact_task2 π_in π_out,
    fun a b c => (swiGLUNet_exact_argmax_task1 π_in zero_lt_one a b).1 c,
    fun a b y => (swiGLUNet_exact_argmax_task2 π_in π_out zero_lt_one a b).1 y⟩

/-- Strict-maximum top-1 router property for `SparseMoE p p p`. -/
def SparseMoERouterStrictMax {p : ℕ} [NeZero p]
    (π_in : Equiv.Perm (ZMod p)) (θ : SparseMoE p p p) : Prop :=
  ∀ x : ZMod p × ZMod p,
    routerScore θ x (zmodEquivFin p (π_in.symm x.1)) = 1 ∧
    (∀ e' : Fin p, e' ≠ zmodEquivFin p (π_in.symm x.1) →
      routerScore θ x e' = 0 ∧
      routerScore θ x e' < routerScore θ x (zmodEquivFin p (π_in.symm x.1)))

/-- **Exact Premise-Matched Witness for `SparseMoE` (Live `routerW` Strict Max + `>4×` Dense-Expert
Active-FLOP Speedup on `Objects.Architecture.CostVector.activeFlops`).** -/
theorem witness_sota_sparseMoE :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (θ : SparseMoE 5 5 5),
      IsValidTopKRouter θ 1 ∧
      SparseMoERouterStrictMax π_in θ ∧
      (sparseMoECost 5 5 5 1).activeFlops = ((2 * 5 * 5 + 5 : ℕ) : ℝ≥0∞) ∧
      (sparseMoECost 5 5 5 1).params = ((2 * 5 * 5 * 5 + 5 * 5 : ℕ) : ℝ≥0∞) ∧
      ((4 : ℕ) : ℝ≥0∞) * (sparseMoECost 5 5 5 1).activeFlops < (quadMLPCost 5 (4 * 5)).activeFlops ∧
      (∀ a b c : ZMod 5, sparseMoELogits θ (a, b) c =
        if c = relabelTarget π_in (a, b) then (1 : ℝ) else 0) ∧
      (∀ a b : ZMod 5, ∀ y : ZMod 2,
        foldModHead 5 2 π_in π_out (sparseMoELogits θ (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (1 : ℝ) else 0) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have hflops := sparseMoE_active_flops_strictly_less_than_dense π_in
  exact ⟨π_in, π_out, tokenRoutedMoE π_in, tokenRoutedMoE_valid_top1 π_in,
    tokenRoutedMoE_router_strict_max π_in, hflops.1, hflops.2.2.1,
    hflops.2.2.2.2.2.1, sparseMoE_exact_task1 π_in, sparseMoE_exact_task2 π_in π_out⟩

/-- **Exact Premise-Matched Witness for Sequential `1 / L`-`ScaledResNet`.** -/
theorem witness_sota_scaledResNet :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (θ : ScaledResNet 5 3 (4 * 5) (2 * 5)) (η wd : ℝ) (t : ℕ),
      0 < η * (1 + wd) ∧
      η * (1 + wd) < 1 ∧
      Real.log 2 / (η * (1 + wd)) < (t : ℝ) ∧
      (∀ (ℓ : Fin 3) (x : ZMod 5 × ZMod 5),
        resL2Norm (fun s =>
          scaledResNetStateAt θ x (ℓ.val + 1) ℓ.isLt s -
            scaledResNetStateAt θ x ℓ.val (Nat.le_of_lt ℓ.isLt) s) =
          Real.sqrt (5 : ℝ) / (3 : ℝ)) ∧
      (∀ (θ' : ScaledResNet 5 3 (4 * 5) (2 * 5)) (x y : ZMod 5 × ZMod 5) (K : ℝ), 0 ≤ K →
        (∀ (ℓ : Fin 3) (h h' : Fin (4 * 5) → ℝ),
          resL2Norm (fun s => resBlockOut (θ'.blocks ℓ) h s - resBlockOut (θ'.blocks ℓ) h' s) ≤
            K * resL2Norm (fun s => h s - h' s)) →
        resL2Norm (fun s => scaledResNetState θ' x s - scaledResNetState θ' y s) ≤
          Real.exp K * resL2Norm (fun s => θ'.E_in x s - θ'.E_in y s)) ∧
      ((fun x => resFeatureSlice (scaledResNetState θ x)) = fourierFeatureMap π_in) ∧
      (∀ x : ZMod 5 × ZMod 5, ∀ c : ZMod 5, c ≠ relabelTarget π_in x →
        spectralPred (scaledResNetLayerFeatures 3 π_in)
          (spectralGDTrajectory (scaledResNetLayerFeatures 3 π_in)
            (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x c <
        spectralPred (scaledResNetLayerFeatures 3 π_in)
          (spectralGDTrajectory (scaledResNetLayerFeatures 3 π_in)
            (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x
          (relabelTarget π_in x)) ∧
      (∀ x : ZMod 5 × ZMod 5, ∀ y : ZMod 2, y ≠ relabelFoldedTarget π_in π_out x →
        spectralPred (scaledResNetLayerFeatures 3 π_in)
          (spectralGDTrajectory (scaledResNetLayerFeatures 3 π_in)
            (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0) η wd
            (fun _ _ => 0) t) x y <
        spectralPred (scaledResNetLayerFeatures 3 π_in)
          (spectralGDTrajectory (scaledResNetLayerFeatures 3 π_in)
            (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0) η wd
            (fun _ _ => 0) t) x (relabelFoldedTarget π_in π_out x)) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let θ := fourierScaledResNet 3 π_in
  let η : ℝ := 1 / 4
  let wd : ℝ := 1
  have hr0 : 0 < η * (1 + wd) := by norm_num [η, wd]
  have hr1 : η * (1 + wd) < 1 := by norm_num [η, wd]
  have ht_cls : Real.log 2 / (η * (1 + wd)) < ((2 : ℕ) : ℝ) := by
    have hlog := log_two_lt_one; norm_num [η, wd]; linarith
  have hlip_all := scaledResNet_depth_independent_lipschitz (p := 5) (L := 3)
    (d := 4 * 5) (m_blk := 2 * 5) (by omega) π_in
  have hgd := scaledResNet_all_layers_simultaneous_gd_convergence (p := 5) (q := 2) (L := 3)
    (by omega) π_in π_out (by norm_num [wd]) hr0 hr1 2 ht_cls
  exact ⟨π_in, π_out, θ, η, wd, 2, hr0, hr1, ht_cls,
    fun ℓ x => (scaledResNet_all_layers_active (p := 5) (L := 3) (by omega) π_in ℓ x).2.2,
    fun θ' x y K hK hblk => (hlip_all.1 θ' x y K hK hblk).2,
    hlip_all.2.2, hgd.2.1, hgd.2.2⟩

/-- **Exact Premise-Matched Witness for `CircularConvNet` (Known-Group `π = 1` ONLY).** -/
theorem witness_sota_circularConvNet :
    ∃ (θ : CircularConvNet 5) (η wd : ℝ) (t : ℕ),
      (∀ (w x : ZMod 5 → ℝ) (k : Fin 5), dftC (circConv w x) k = dftC w k * dftC x k) ∧
      (circConvNetCost 5).params * ((12 * 5 : ℕ) : ℝ≥0∞) = (quadMLPCost 5 (4 * 5)).params ∧
      (circConvNetCost 5).activeFlops = ((5 * 5 : ℕ) : ℝ≥0∞) ∧
      (circConvNetCost 5 + foldModHeadCost 5 2).params = ((5 + 5 * 2 : ℕ) : ℝ≥0∞) ∧
      (∀ a b c : ZMod 5, circConvNetLogits θ (a, b) c = if c = addTarget 5 (a, b) then (1 : ℝ) else 0) ∧
      (∀ a b : ZMod 5, ∀ y : ZMod 2,
        foldModHead 5 2 1 1 (circConvNetLogits θ (a, b)) y =
          if y = foldedTarget 5 2 (a, b) then (1 : ℝ) else 0) ∧
      (∀ a b c : ZMod 5, c ≠ addTarget 5 (a, b) →
        circConvNetLogits ⟨circConvFilterGDTrajectory (p := 5) η wd (fun _ => 0) t⟩ (a, b) c <
        circConvNetLogits ⟨circConvFilterGDTrajectory (p := 5) η wd (fun _ => 0) t⟩ (a, b)
          (addTarget 5 (a, b))) := by
  let η : ℝ := 1 / 4
  let wd : ℝ := 1
  have hr0 : 0 < η * (1 + wd) := by norm_num [η, wd]
  have hr1 : η * (1 + wd) < 1 := by norm_num [η, wd]
  have ht_cls : Real.log 2 / (η * (1 + wd)) < ((2 : ℕ) : ℝ) := by
    have hlog := log_two_lt_one; norm_num [η, wd]; linarith
  have hsep := circularConvNet_param_separation_vs_dense_mlp (p := 5) (q := 2) (by omega)
  have hgd := circularConvNet_gd_convergence_task1 (p := 5) (by norm_num [wd]) hr0 hr1 2 ht_cls
  exact ⟨canonicalConvNet 5, η, wd, 2,
    fun w x k => circularConv_fourier_diagonalization (p := 5) w x k,
    hsep.2.1, rfl, hsep.2.2.2.1,
    circularConvNet_exact_task1 (p := 5),
    circularConvNet_exact_task2 (p := 5) (q := 2),
    hgd.2⟩

/-- **Exact Premise-Matched Witness for `circularConvNet_cannot_solve_arbitrary_relabel` /
`circularConvNet_cannot_solve_swap01`.** -/
theorem witness_circularConv_cannot_solve_arbitrary_relabel :
    ∃ (π : Equiv.Perm (ZMod 5)),
      4 ≤ (5 : ℕ) ∧
      π = Equiv.swap (0 : ZMod 5) 1 ∧
      (∀ θ : CircularConvNet 5,
        ¬ (∀ a b c : ZMod 5, c ≠ relabelTarget π (a, b) →
          circConvNetLogits θ (a, b) c <
            circConvNetLogits θ (a, b) (relabelTarget π (a, b)))) ∧
      (∃ π' : Equiv.Perm (ZMod 5), ∀ θ : CircularConvNet 5,
        ¬ (∀ a b c : ZMod 5, c ≠ relabelTarget π' (a, b) →
          circConvNetLogits θ (a, b) c <
            circConvNetLogits θ (a, b) (relabelTarget π' (a, b)))) := by
  let π : Equiv.Perm (ZMod 5) := Equiv.swap (0 : ZMod 5) 1
  have h4 : 4 ≤ (5 : ℕ) := by omega
  have hsw : ∀ θ : CircularConvNet 5,
      ¬ (∀ a b c : ZMod 5, c ≠ relabelTarget π (a, b) →
        circConvNetLogits θ (a, b) c <
          circConvNetLogits θ (a, b) (relabelTarget π (a, b))) :=
    fun θ => circularConvNet_cannot_solve_swap01 (p := 5) h4 θ
  have harb := circularConvNet_cannot_solve_arbitrary_relabel (p := 5) h4
  exact ⟨π, h4, rfl, hsw, harb⟩

/-- **Exact Premise-Matched Witness for `CayleyGNN`.** -/
theorem witness_sota_cayleyGNN :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (θ : CayleyGNN 5 (2 * 5)),
      (∀ a b c : ZMod 5, cayleyGNNLogits θ (a, b) c = cayleyGNNLogits θ (b, a) c) ∧
      cayleyGNNAgg θ = fourierFeatureMap π_in ∧
      (∀ a b c : ZMod 5, cayleyGNNLogits θ (a, b) c =
        if c = relabelTarget π_in (a, b) then (5 : ℝ) else 0) ∧
      (∀ a b : ZMod 5, ∀ y : ZMod 2,
        foldModHead 5 2 π_in π_out (cayleyGNNLogits θ (a, b)) y =
          if y = relabelFoldedTarget π_in π_out (a, b) then (5 : ℝ) else 0) ∧
      (cayleyGNNCost 5 (2 * 5)).params = ((12 * 5 * 5 : ℕ) : ℝ≥0∞) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let θ := fourierCayleyGNN π_in
  exact ⟨π_in, π_out, θ, cayleyGNN_permutation_symmetric θ,
    cayleyGNN_internal_fourier_rep π_in, cayleyGNN_exact_task1 π_in,
    cayleyGNN_exact_task2 π_in π_out, (cayleyGNN_cost π_in).1⟩

/-! ## Section 4: Sharp Task-2 Lower Bounds & Symmetric Label-Noise Witnesses (`Task2TightAndNoise`) -/

/-- **Exact Premise-Matched Witness for `folded_contaminated_sharp_breakdown_leCam_lower_bound`.** -/
theorem witness_task2_sharp_contamination_breakdown_293_2 :
    ∃ (π_in : Equiv.Perm (ZMod 293)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ) (ε : ℝ≥0∞)
      (Q₁ Q₂ : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
      (S₁ S₂ : Measure (Fin n → (ZMod 293 × ZMod 293) × ZMod 2)),
      Nat.Prime 293 ∧ Nat.Prime 2 ∧
      ENNReal.ofReal (4 * (2 : ℝ) / ((293 : ℝ) * (293 : ℝ))) ≤ ε ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw 293 2 π_in π_out) Q₁ ε S₁ ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw 293 2
        (Equiv.swap (π_in 0) (π_in (2 : ZMod 293)) * π_in) π_out) Q₂ ε S₂ ∧
      Probability.tvDist S₁ S₂ = 0 ∧
      (∀ A : (Fin n → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
        ENNReal.ofReal ((2 : ℝ) / ((293 : ℝ) * (293 : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget π_in π_out)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (2 : ZMod 293)) * π_in) π_out)) ∂S₂)) := by
  let π_in : Equiv.Perm (ZMod 293) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let ε : ℝ≥0∞ := ENNReal.ofReal (4 * (2 : ℝ) / ((293 : ℝ) * (293 : ℝ)))
  have hε_hi : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  obtain ⟨Q₁, Q₂, S₁, S₂, hG₁, hG₂, htv, _, hrisk⟩ :=
    folded_contaminated_sharp_breakdown_leCam_lower_bound prime_293 prime_2 (by omega)
      (by omega) π_in π_out 1 le_rfl hε_hi
  exact ⟨π_in, π_out, 1, ε, Q₁, Q₂, S₁, S₂, prime_293, prime_2, le_rfl, hG₁, hG₂, htv, hrisk⟩

/-- Structured upper-side witness certificate for Task-2 Huber contamination expected risk. -/
structure FoldedContaminatedUpperWitness (p q_out n : ℕ) [NeZero p] [NeZero q_out]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q_out)) (ε : ℝ≥0∞)
    (Q : Measure ((ZMod p × ZMod p) × ZMod q_out))
    (S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q_out))
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod q_out) → (ZMod p × ZMod p → ZMod q_out)) : Prop where
  guarded : Sampling.GuardedContaminated (foldedIidExampleLaw p q_out π_in π_out) Q ε S
  eps_le : ε ≤ ENNReal.ofReal ((q_out : ℝ) / (6 * ((p : ℝ) * (p : ℝ))))
  sample_ge :
    (18 * ((p : ℝ) * (p : ℝ)) / (q_out : ℝ)) *
      Real.log (4 * ((p : ℝ) * (p : ℝ)) *
        (((Nat.factorial p * Nat.factorial q_out) / 2 : ℕ) : ℝ)) ≤ (n : ℝ)
  erm_mem : ∀ d, erm d ∈ foldedHypothesisClass p q_out
  erm_min : ∀ d, foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out)
  bochner_lt :
    ∫ d, foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out) ∂S <
      (q_out : ℝ) / ((p : ℝ) * (p : ℝ))
  lebesgue_lt :
    ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)) ∂S <
      ENNReal.ofReal ((q_out : ℝ) / ((p : ℝ) * (p : ℝ)))

/-- Structured lower-side witness certificate for Task-2 Huber contamination expected risk. -/
structure FoldedContaminatedLowerWitness (p q_out : ℕ) [NeZero p] [NeZero q_out]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q_out)) (ε : ℝ≥0∞)
    (Q : Measure ((ZMod p × ZMod p) × ZMod q_out))
    (S : Measure (Fin 1 → (ZMod p × ZMod p) × ZMod q_out)) : Prop where
  eps_ge : ENNReal.ofReal (4 * (q_out : ℝ) / ((p : ℝ) * (p : ℝ))) ≤ ε
  eps_le_one : ε ≤ 1
  guarded : Sampling.GuardedContaminated (foldedIidExampleLaw p q_out π_in π_out) Q ε S
  bochner_ge :
    (q_out : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
      ∫ _, foldedDisagreeFrac (relabelFoldedTarget (p := p) (qMod := q_out) 1 1)
        (relabelFoldedTarget π_in π_out) ∂S
  lebesgue_ge :
    ENNReal.ofReal ((q_out : ℝ) / ((p : ℝ) * (p : ℝ))) ≤
      ∫⁻ _, ENNReal.ofReal (foldedDisagreeFrac (relabelFoldedTarget (p := p) (qMod := q_out) 1 1)
        (relabelFoldedTarget π_in π_out)) ∂S

/-- **Exact Premise-Matched Witness for `folded_contaminated_expected_risk_upper_q_div_psq` on `(293, 2)`.** -/
theorem witness_folded_contaminated_expected_risk_upper_293_2 :
    ∃ (π_in : Equiv.Perm (ZMod 293)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ) (ε : ℝ≥0∞)
      (Q : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
      (S : Measure (Fin n → (ZMod 293 × ZMod 293) × ZMod 2))
      (erm : (Fin n → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2)),
      Nat.Prime 293 ∧ Nat.Prime 2 ∧ 2 < 293 ∧ 5 ≤ 293 ∧
      FoldedContaminatedUpperWitness 293 2 n π_in π_out ε Q S erm ∧
      (∀ A : (Fin 1 → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
        ∃ (π₁ : Equiv.Perm (ZMod 293)) (π₂ : Equiv.Perm (ZMod 2))
          (Q' : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
          (S' : Measure (Fin 1 → (ZMod 293 × ZMod 293) × ZMod 2)),
          Sampling.GuardedContaminated (foldedIidExampleLaw 293 2 π₁ π₂) Q'
            (ENNReal.ofReal (4 * (2 : ℝ) / ((293 : ℝ) * (293 : ℝ)))) S' ∧
          ((2 : ℝ) / ((293 : ℝ) * (293 : ℝ)) ≤
            ∫ d, foldedDisagreeFrac (A d) (relabelFoldedTarget π₁ π₂) ∂S')) := by
  let π_in : Equiv.Perm (ZMod 293) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let B : ℝ := (18 * ((293 : ℝ) * (293 : ℝ)) / (2 : ℝ)) *
    Real.log (4 * ((293 : ℝ) * (293 : ℝ)) * (((Nat.factorial 293 * Nat.factorial 2) / 2 : ℕ) : ℝ))
  let n : ℕ := max 1 (Nat.ceil B)
  let Q : Measure ((ZMod 293 × ZMod 293) × ZMod 2) := Measure.dirac ((0, 0), 0)
  let ε : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) / (6 * ((293 : ℝ) * (293 : ℝ))))
  let S : Measure (Fin n → (ZMod 293 × ZMod 293) × ZMod 2) :=
    StatLean.StatisticalLearning.sampleLaw
      ((1 - ε) • foldedIidExampleLaw 293 2 π_in π_out + ε • Q) n
  have hε_le1 : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hG : Sampling.GuardedContaminated (foldedIidExampleLaw 293 2 π_in π_out) Q ε S :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in π_out, inferInstance, hε_le1⟩
  have hsample : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 (Nat.ceil B))
  have hfin : (foldedHypothesisClass 293 2).Finite := Set.toFinite _
  let Hfin : Finset (ZMod 293 × ZMod 293 → ZMod 2) := hfin.toFinset
  have hHne : Hfin.Nonempty := ⟨relabelFoldedTarget 1 1, hfin.mem_toFinset.mpr ⟨(1, 1), rfl⟩⟩
  let erm : (Fin n → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2) :=
    fun d => Classical.choose (Finset.exists_min_image Hfin (foldedEmpErrRate d) hHne)
  have herm_mem : ∀ d, erm d ∈ foldedHypothesisClass 293 2 := fun d =>
    hfin.mem_toFinset.mp (Classical.choose_spec (Finset.exists_min_image Hfin (foldedEmpErrRate d) hHne)).1
  have herm_min : ∀ d,
      foldedEmpErrRate d (erm d) ≤ foldedEmpErrRate d (relabelFoldedTarget π_in π_out) := fun d =>
    (Classical.choose_spec (Finset.exists_min_image Hfin (foldedEmpErrRate d) hHne)).2
      (relabelFoldedTarget π_in π_out) (hfin.mem_toFinset.mpr ⟨(π_in, π_out), rfl⟩)
  have hup := folded_contaminated_expected_risk_upper_q_div_psq prime_293 prime_2 (by omega)
    π_in π_out hG le_rfl hsample erm herm_mem herm_min
  have hbr := (folded_contaminated_sharp_theta_q_div_psq_bracket prime_293 prime_2
    (by omega) (by omega)).2 (ε := ENNReal.ofReal (4 * (2 : ℝ) / ((293 : ℝ) * (293 : ℝ))))
    le_rfl (ENNReal.ofReal_le_one.mpr (by norm_num)) 1
  exact ⟨π_in, π_out, n, ε, Q, S, erm, prime_293, prime_2, by omega, by omega,
    ⟨hG, le_rfl, hsample, herm_mem, herm_min, hup.2.1, hup.2.2⟩,
    fun A => by obtain ⟨π₁, π₂, Q', S', hG', hri, _⟩ := hbr A; exact ⟨π₁, π₂, Q', S', hG', hri⟩⟩

/-- **Exact Premise-Matched Witness for `folded_contaminated_sharp_theta_q_div_psq_bracket` on `(5, 2)`.** -/
theorem witness_task2_contaminated_theta_q_div_psq_bracket :
    ∃ (π_in_up π_in_lo : Equiv.Perm (ZMod 5)) (π_out_up π_out_lo : Equiv.Perm (ZMod 2))
      (n_up : ℕ) (ε_up ε_lo : ℝ≥0∞)
      (Q_up Q_lo : Measure ((ZMod 5 × ZMod 5) × ZMod 2))
      (S_up : Measure (Fin n_up → (ZMod 5 × ZMod 5) × ZMod 2))
      (S_lo : Measure (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 2))
      (erm : (Fin n_up → (ZMod 5 × ZMod 5) × ZMod 2) → (ZMod 5 × ZMod 5 → ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ (2 : ℕ) < 5 ∧ (5 : ℕ) ≤ 5 ∧
      FoldedContaminatedUpperWitness 5 2 n_up π_in_up π_out_up ε_up Q_up S_up erm ∧
      FoldedContaminatedLowerWitness 5 2 π_in_lo π_out_lo ε_lo Q_lo S_lo := by
  let π_in_up : Equiv.Perm (ZMod 5) := 1
  let π_out_up : Equiv.Perm (ZMod 2) := 1
  let n_up : ℕ := 2250
  let ε_up : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) / (6 * ((5 : ℝ) * (5 : ℝ))))
  have hε_up_le1 : ε_up ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  let Q_up : Measure ((ZMod 5 × ZMod 5) × ZMod 2) := Measure.dirac ((0, 0), 0)
  let S_up : Measure (Fin n_up → (ZMod 5 × ZMod 5) × ZMod 2) :=
    StatLean.StatisticalLearning.sampleLaw
      ((1 - ε_up) • foldedIidExampleLaw 5 2 π_in_up π_out_up + ε_up • Q_up) n_up
  have hG_up : Sampling.GuardedContaminated (foldedIidExampleLaw 5 2 π_in_up π_out_up) Q_up ε_up S_up :=
    ⟨rfl, instIsProbabilityMeasureFoldedIidExampleLaw π_in_up π_out_up, inferInstance, hε_up_le1⟩
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog10 :
      Real.log (4 * ((5 : ℝ) * (5 : ℝ)) *
        (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ)) < (10 : ℕ) := by
    refine log_lt_of_lt_pow_base (b := 2.7) (k := 10) ?_ (by norm_num) he27 (by omega) ?_
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
  have hsample :
      (18 * ((5 : ℝ) * (5 : ℝ)) / (2 : ℝ)) *
        Real.log (4 * ((5 : ℝ) * (5 : ℝ)) *
          (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ)) ≤ (n_up : ℝ) := by
    norm_num [n_up] at hlog10 ⊢; linarith
  have hfin : (foldedHypothesisClass 5 2).Finite := Set.toFinite _
  let Hfin : Finset (ZMod 5 × ZMod 5 → ZMod 2) := hfin.toFinset
  have hHne : Hfin.Nonempty := ⟨relabelFoldedTarget 1 1, hfin.mem_toFinset.mpr ⟨(1, 1), rfl⟩⟩
  let erm : (Fin n_up → (ZMod 5 × ZMod 5) × ZMod 2) → (ZMod 5 × ZMod 5 → ZMod 2) :=
    fun d => Classical.choose (Finset.exists_min_image Hfin (foldedEmpErrRate d) hHne)
  have herm_mem : ∀ d, erm d ∈ foldedHypothesisClass 5 2 := fun d =>
    hfin.mem_toFinset.mp (Classical.choose_spec (Finset.exists_min_image Hfin (foldedEmpErrRate d) hHne)).1
  have herm_min : ∀ d, foldedEmpErrRate d (erm d) ≤
      foldedEmpErrRate d (relabelFoldedTarget π_in_up π_out_up) := fun d =>
    (Classical.choose_spec (Finset.exists_min_image Hfin (foldedEmpErrRate d) hHne)).2
      (relabelFoldedTarget π_in_up π_out_up) (hfin.mem_toFinset.mpr ⟨(π_in_up, π_out_up), rfl⟩)
  have hup := folded_contaminated_expected_risk_upper_q_div_psq prime_5 prime_2 (by omega)
    π_in_up π_out_up hG_up le_rfl hsample erm herm_mem herm_min
  let ε_lo : ℝ≥0∞ := ENNReal.ofReal (4 * (2 : ℝ) / ((5 : ℝ) * (5 : ℝ)))
  have hε_lo_le1 : ε_lo ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have hbr := folded_contaminated_sharp_theta_q_div_psq_bracket prime_5 prime_2 (by omega) le_rfl
  obtain ⟨π_in_lo, π_out_lo, Q_lo, S_lo, hG_lo, hint_lo, hlint_lo⟩ :=
    hbr.2 le_rfl hε_lo_le1 1 (fun _ => relabelFoldedTarget (p := 5) (qMod := 2) 1 1)
  exact ⟨π_in_up, π_in_lo, π_out_up, π_out_lo, n_up, ε_up, ε_lo, Q_up, Q_lo, S_up, S_lo, erm,
    prime_5, prime_2, by omega, le_rfl,
    ⟨hG_up, le_rfl, hsample, herm_mem, herm_min, hup.2.1, hup.2.2⟩,
    ⟨le_rfl, hε_lo_le1, hG_lo, hint_lo, hlint_lo⟩⟩

/-- **Exact Premise-Matched Witness for `folded_contaminated_separation_vs_task1` on `(293, 2)`.** -/
theorem witness_task2_contamination_separation_vs_task1_293_2 :
    ∃ (π_in : Equiv.Perm (ZMod 293)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ) (ε : ℝ≥0∞)
      (Q₁ : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
      (S₁ S₂ : Measure (Fin n → (ZMod 293 × ZMod 293) × ZMod 2)),
      Nat.Prime 293 ∧ Nat.Prime 2 ∧ 144 * 2 < 293 ∧
      48 * (293 : ℝ) * Real.log (6 * (293 : ℝ) / (1 / 2 : ℝ)) ≤ (n : ℝ) ∧
      (∀ (Q : Measure ((ZMod 293 × ZMod 293) × ZMod 293))
        (S : Measure (Fin n → (ZMod 293 × ZMod 293) × ZMod 293)),
        Sampling.GuardedContaminated (iidExampleLaw 293 π_in) Q ε S →
        S {d | ∃ f ∈ relabelHypothesisClass 293, f ≠ relabelTarget π_in ∧
          empErrRate d f ≤ empErrRate d (relabelTarget π_in)} ≤ ENNReal.ofReal (1 / 2 : ℝ)) ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw 293 2 π_in π_out) Q₁ ε S₁ ∧
      Probability.tvDist S₁ S₂ = 0 := by
  let π_in : Equiv.Perm (ZMod 293) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog9 : Real.log (6 * (293 : ℝ) / (1 / 2 : ℝ)) < (9 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.7) (k := 9) (by norm_num) (by norm_num) he27 (by omega)
      (by norm_num)
  have hsample : 48 * (293 : ℝ) * Real.log (6 * (293 : ℝ) / (1 / 2 : ℝ)) ≤ ((127000 : ℕ) : ℝ) := by
    norm_num at hlog9 ⊢; linarith
  obtain ⟨ε, _, ht1, Q₁, _, S₁, S₂, hG₁, _, htv, _, _⟩ :=
    folded_contaminated_separation_vs_task1 prime_293 prime_2 (by omega) π_in π_out
      (by norm_num) (by norm_num) hsample
  exact ⟨π_in, π_out, 127000, ε, Q₁, S₁, S₂, prime_293, prime_2, by omega, hsample, ht1, hG₁, htv⟩

/-- **Exact Premise-Matched Witness for `folded_{wor,iid}_twoPoint_sharp_swap0q_lower_bound`.** -/
theorem witness_task2_wor_twoPoint_sharp_17_3 :
    ∃ (π_in : Equiv.Perm (ZMod 17)) (π_out : Equiv.Perm (ZMod 3)) (n : ℕ)
      (S₁ S₂ : Measure (Fin n → (ZMod 17 × ZMod 17) × ZMod 3)),
      Nat.Prime 17 ∧ Nat.Prime 3 ∧
      (n : ℝ) ≤ ((17 : ℝ) * (17 : ℝ)) / (8 * (3 : ℝ)) ∧
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁ ∧
      Sampling.WithoutReplacement
        (relabelFoldedTask (Equiv.swap (π_in 0) (π_in (3 : ZMod 17)) * π_in) π_out) S₂ ∧
      (∀ A : (Fin n → (ZMod 17 × ZMod 17) × ZMod 3) → (ZMod 17 × ZMod 17 → ZMod 3),
        ENNReal.ofReal (1 / 4) ≤
          max (S₁ {d | A d ≠ relabelFoldedTarget π_in π_out})
              (S₂ {d | A d ≠ relabelFoldedTarget
                (Equiv.swap (π_in 0) (π_in (3 : ZMod 17)) * π_in) π_out})) ∧
      (∀ A : (Fin n → (ZMod 17 × ZMod 17) × ZMod 3) → (ZMod 17 × ZMod 17 → ZMod 3),
        ENNReal.ofReal ((3 : ℝ) / (2 * (17 : ℝ) * (17 : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget π_in π_out)) ∂foldedIidDatasetLaw 17 3 π_in π_out n)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (3 : ZMod 17)) * π_in) π_out))
                ∂foldedIidDatasetLaw 17 3
                  (Equiv.swap (π_in 0) (π_in (3 : ZMod 17)) * π_in) π_out n)) := by
  let π_in : Equiv.Perm (ZMod 17) := 1
  let π_out : Equiv.Perm (ZMod 3) := 1
  let π₂ : Equiv.Perm (ZMod 17) := Equiv.swap (π_in 0) (π_in (3 : ZMod 17)) * π_in
  let S₁ := foldedWithoutReplacementLaw 17 3 π_in π_out 12
  let S₂ := foldedWithoutReplacementLaw 17 3 π₂ π_out 12
  have hn : ((12 : ℕ) : ℝ) ≤ ((17 : ℝ) * (17 : ℝ)) / (8 * (3 : ℝ)) := by norm_num
  have hS₁ : Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S₁ :=
    foldedWithoutReplacementLaw_withoutReplacement π_in π_out 12
  have hS₂ : Sampling.WithoutReplacement (relabelFoldedTask π₂ π_out) S₂ :=
    foldedWithoutReplacementLaw_withoutReplacement π₂ π_out 12
  exact ⟨π_in, π_out, 12, S₁, S₂, prime_17, prime_3, hn, hS₁, hS₂,
    fun A => by
      have h := folded_wor_twoPoint_sharp_swap0q_lower_bound prime_17 prime_3 (by omega)
        (by omega) π_in π_out hn hS₁ hS₂ A
      exact h.1.trans h.2.1,
    fun A => by
      have h := folded_iid_twoPoint_sharp_swap0q_lower_bound prime_17 prime_3 (by omega)
        (by omega) π_in π_out hn A
      exact h.2.2.1.trans h.2.2.2⟩

/-- **Exact Premise-Matched Witness for `folded_iid_multiSwap_minimax_log_lower_bound` on `(47, 2)`.** -/
theorem witness_task2_iid_multiSwap_minimax_log_47_2 :
    ∃ (π_out : Equiv.Perm (ZMod 2)) (n : ℕ),
      Nat.Prime 47 ∧ Nat.Prime 2 ∧ 16 * 2 ≤ 47 ∧
      (n : ℝ) ≤ ((47 : ℝ) * (47 : ℝ)) / (16 * (2 : ℝ)) * Real.log ((47 : ℝ) / (8 * (2 : ℝ))) ∧
      (∀ A : (Fin n → (ZMod 47 × ZMod 47) × ZMod 2) → (ZMod 47 × ZMod 47 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in : Equiv.Perm (ZMod 47),
            foldedIidDatasetLaw 47 2 π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out}) ∧
      (∀ A : (Fin n → (ZMod 47 × ZMod 47) × ZMod 2) → (ZMod 47 × ZMod 47 → ZMod 2),
        ENNReal.ofReal ((2 : ℝ) / ((47 : ℝ) * (47 : ℝ))) ≤
          ⨆ π_in : Equiv.Perm (ZMod 47),
            ∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d) (relabelFoldedTarget π_in π_out))
              ∂foldedIidDatasetLaw 47 2 π_in π_out n) := by
  let π_out : Equiv.Perm (ZMod 2) := 1
  have he : Real.exp 1 < (47 : ℝ) / (8 * (2 : ℝ)) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog1 : (1 : ℝ) < Real.log ((47 : ℝ) / (8 * (2 : ℝ))) := by
    have h := Real.log_lt_log (Real.exp_pos 1) he; rwa [Real.log_exp] at h
  have hn : ((69 : ℕ) : ℝ) ≤
      ((47 : ℝ) * (47 : ℝ)) / (16 * (2 : ℝ)) * Real.log ((47 : ℝ) / (8 * (2 : ℝ))) := by
    have hpos : (0 : ℝ) < ((47 : ℝ) * (47 : ℝ)) / (16 * (2 : ℝ)) := by norm_num
    nlinarith
  exact ⟨π_out, 69, prime_47, prime_2, by omega, hn,
    fun A => (folded_iid_multiSwap_minimax_log_lower_bound prime_47 prime_2 (by omega) π_out hn A).1,
    fun A => (folded_iid_multiSwap_minimax_log_lower_bound prime_47 prime_2 (by omega) π_out hn A).2⟩

/-- **Exact Premise-Matched Witness for `task2_strictly_harder_than_task1_exact_recovery` on `(2003, 2)`.** -/
theorem witness_task2_strictly_harder_than_task1_2003_2 :
    ∃ (π_in : Equiv.Perm (ZMod 2003)) (π_out : Equiv.Perm (ZMod 2)) (n : ℕ),
      Nat.Prime 2003 ∧ Nat.Prime 2 ∧
      64 * (2 : ℝ) * Real.log (4 * (2003 : ℝ) / (1 / 10 : ℝ)) + 1 ≤ (2003 : ℝ) ∧
      8 * (2003 : ℝ) * Real.log (4 * (2003 : ℝ) / (1 / 10 : ℝ)) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ ((2003 : ℝ) * (2003 : ℝ)) / (8 * (2 : ℝ)) ∧
      iidDatasetLaw 2003 π_in n
        {d | ∃ f ∈ relabelHypothesisClass 2003, f ≠ relabelTarget π_in ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal (1 / 10 : ℝ) ∧
      (∀ A : (Fin n → (ZMod 2003 × ZMod 2003) × ZMod 2) → (ZMod 2003 × ZMod 2003 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          max (foldedIidDatasetLaw 2003 2 π_in π_out n {d | A d ≠ relabelFoldedTarget π_in π_out})
              (foldedIidDatasetLaw 2003 2
                  (Equiv.swap (π_in 0) (π_in (2 : ZMod 2003)) * π_in) π_out n
                {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (2 : ZMod 2003)) * π_in) π_out})) := by
  let π_in : Equiv.Perm (ZMod 2003) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have he2718 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog12 : Real.log (4 * (2003 : ℝ) / (1 / 10 : ℝ)) < (12 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.718) (k := 12) (by norm_num) (by norm_num) he2718 (by omega)
      (by norm_num)
  have hgap : 64 * (2 : ℝ) * Real.log (4 * (2003 : ℝ) / (1 / 10 : ℝ)) + 1 ≤ (2003 : ℝ) := by
    norm_num at hlog12 ⊢; linarith
  obtain ⟨n, hlo, hhi, ht1, ht2, _⟩ :=
    task2_strictly_harder_than_task1_exact_recovery prime_2003 prime_2 (by omega) π_in π_out
      (by norm_num) (by norm_num) hgap
  exact ⟨π_in, π_out, n, prime_2003, prime_2, hgap, hlo, hhi, ht1, ht2⟩

/-- **Task-1 Symmetric-Label-Noise Identifiability (`η < 1`):** every wrong hypothesis
`h ≠ relabelTarget π` incurs strictly positive excess population `0-1` risk above `bestRisk`. -/
theorem task1_symLabelNoise_identifiable_of_lt_one {p : ℕ} [NeZero p]
    (π : Equiv.Perm (ZMod p)) {κ : Kernel (ZMod p × ZMod p) (ZMod p)} {η : ℝ≥0∞}
    (hG : Task.GuardedSymmetricLabelNoise κ (relabelTarget π) η)
    (hη : η < 1)
    (h : ZMod p × ZMod p → ZMod p) (hne : h ≠ relabelTarget π) :
    0 < StatLean.StatisticalLearning.risk
          ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
          Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss h -
        StatLean.StatisticalLearning.bestRisk
          ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ κ)
          {g : ZMod p × ZMod p → ZMod p | Measurable g}
          Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss := by
  rw [(task1_symLabelNoise_exact_excessRisk π hG h).2.2]
  have hη_real : η.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hη
  have h1m : 0 < 1 - η.toReal := by linarith
  have hdis : 0 < disagreeFrac h (relabelTarget π) := by
    have hex : ∃ x : ZMod p × ZMod p, h x ≠ relabelTarget π x := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨x, hx⟩ := hex
    have hcard_pos : 0 < (disagreeSet h (relabelTarget π)).card :=
      Finset.card_pos.mpr ⟨x, by simp [disagreeSet, hx]⟩
    have hXpos : (0 : ℝ) < (Fintype.card (ZMod p × ZMod p) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    unfold disagreeFrac disagreeCount
    exact div_pos (Nat.cast_pos.mpr hcard_pos) hXpos
  exact mul_pos h1m hdis

/-- **Exact Premise-Matched Witness for Task-1 Symmetric-Label-Noise Excess Risk & ERM PAC Bound.** -/
theorem witness_task1_symLabelNoise_erm_pac :
    ∃ (π : Equiv.Perm (ZMod 5)) (κ : Kernel (ZMod 5 × ZMod 5) (ZMod 5)) (η : ℝ≥0∞)
      (erm : (Fin 100 → (ZMod 5 × ZMod 5) × ZMod 5) → (ZMod 5 × ZMod 5 → ZMod 5)),
      Task.GuardedSymmetricLabelNoise κ (relabelTarget π) η ∧
      η < 1 ∧
      (∀ h : ZMod 5 × ZMod 5 → ZMod 5,
        StatLean.StatisticalLearning.risk
            ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ)
            Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss h -
          StatLean.StatisticalLearning.bestRisk
            ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ)
            {g : ZMod 5 × ZMod 5 → ZMod 5 | Measurable g}
            Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss =
          (1 - η.toReal) * disagreeFrac h (relabelTarget π)) ∧
      StatLean.StatisticalLearning.sampleLaw
          ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ) 100
          {d | (1 / 2 : ℝ) < disagreeFrac (erm d) (relabelTarget π)} ≤
        ENNReal.ofReal
          (2 * ((Nat.factorial 5 / Nat.totient 5 : ℕ) : ℝ) *
            Real.exp (-((100 : ℕ) : ℝ) * (1 - η.toReal) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2)) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let η : ℝ≥0∞ := ENNReal.ofReal (1 / 4 : ℝ)
  have hη_lt : η < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  let κ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel (relabelTarget π) η
  have hG : Task.GuardedSymmetricLabelNoise κ (relabelTarget π) η :=
    Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded (relabelTarget π) hη_lt.le
  obtain ⟨erm, herm_mem, herm_min⟩ :=
    exists_finiteClassERM (n := 100) (task1HypothesisFinset 5) (task1HypothesisFinset_nonempty 5)
      (relabelHypothesisClass 5) mem_task1HypothesisFinset
      Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss
  exact ⟨π, κ, η, erm, hG, hη_lt,
    fun h => (task1_symLabelNoise_exact_excessRisk π hG h).2.2,
    task1_symLabelNoise_erm_pac_bound π hG hη_lt (by omega) (ε := 1 / 2) (by norm_num)
      erm herm_mem herm_min⟩

/-- **Exact Premise-Matched Witness for `task1_symLabelNoise_leCam_lower_bound`.** -/
theorem witness_task1_symLabelNoise_leCam_lower_bound :
    ∃ (π : Equiv.Perm (ZMod 5)) (u v : ZMod 5) (η : ℝ≥0∞)
      (κ₁ κ₂ : Kernel (ZMod 5 × ZMod 5) (ZMod 5)),
      u ≠ v ∧ 0 < η ∧
      Task.GuardedSymmetricLabelNoise κ₁ (relabelTarget π) η ∧
      Task.GuardedSymmetricLabelNoise κ₂ (relabelTarget (Equiv.swap u v * π)) η ∧
      ((1 : ℕ) : ℝ) * (12 * (1 - η.toReal) ^ 2) ≤ η.toReal ∧
      (∀ A : (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 5) → (ZMod 5 × ZMod 5 → ZMod 5),
        ENNReal.ofReal (1 / 4) ≤
          max (StatLean.StatisticalLearning.sampleLaw
                ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁) 1
                {d | A d ≠ relabelTarget π})
              (StatLean.StatisticalLearning.sampleLaw
                ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₂) 1
                {d | A d ≠ relabelTarget (Equiv.swap u v * π)})) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let u : ZMod 5 := 0
  let v : ZMod 5 := 1
  have huv : u ≠ v := by decide
  let η : ℝ≥0∞ := ENNReal.ofReal (3 / 4 : ℝ)
  have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (by norm_num)
  have hη_le1 : η ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  let κ₁ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel (relabelTarget π) η
  let κ₂ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel
    (relabelTarget (Equiv.swap u v * π)) η
  have hG₁ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelTarget π) hη_le1
  have hG₂ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelTarget (Equiv.swap u v * π)) hη_le1
  have hsmall : ((1 : ℕ) : ℝ) * (12 * (1 - η.toReal) ^ 2) ≤ η.toReal := by
    rw [show η.toReal = 3 / 4 from ENNReal.toReal_ofReal (by norm_num)]; norm_num
  exact ⟨π, u, v, η, κ₁, κ₂, huv, hη_pos, hG₁, hG₂, hsmall,
    fun A => (task1_symLabelNoise_leCam_lower_bound (p := 5) le_rfl π huv hG₁ hG₂ hη_pos hsmall A).1⟩

/-- **Exact Premise-Matched Witness for Task-2 Symmetric-Label-Noise Excess Risk & ERM PAC Bound.** -/
theorem witness_task2_symLabelNoise_erm_pac :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (κ : Kernel (ZMod 5 × ZMod 5) (ZMod 2)) (η : ℝ≥0∞)
      (erm : (Fin 100 → (ZMod 5 × ZMod 5) × ZMod 2) → (ZMod 5 × ZMod 5 → ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧
      Task.GuardedSymmetricLabelNoise κ (relabelFoldedTarget π_in π_out) η ∧
      η < 1 ∧
      (∀ h : ZMod 5 × ZMod 5 → ZMod 2,
        StatLean.StatisticalLearning.risk
            ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ)
            Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss h -
          StatLean.StatisticalLearning.bestRisk
            ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ)
            {g : ZMod 5 × ZMod 5 → ZMod 2 | Measurable g}
            Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss =
          (1 - η.toReal) * foldedDisagreeFrac h (relabelFoldedTarget π_in π_out)) ∧
      StatLean.StatisticalLearning.sampleLaw
          ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ) 100
          {d | (1 / 2 : ℝ) < foldedDisagreeFrac (erm d) (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal
          (2 * (((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) *
            Real.exp (-((100 : ℕ) : ℝ) * (1 - η.toReal) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2)) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let η : ℝ≥0∞ := ENNReal.ofReal (1 / 4 : ℝ)
  have hη_lt : η < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  let κ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel
    (relabelFoldedTarget π_in π_out) η
  have hG := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelFoldedTarget π_in π_out) hη_lt.le
  obtain ⟨erm, herm_mem, herm_min⟩ :=
    exists_finiteClassERM (n := 100) (foldedHypothesisFinset 5 2)
      (foldedHypothesisFinset_nonempty 5 2)
      (foldedHypothesisClass 5 2) mem_foldedHypothesisFinset
      Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss
  exact ⟨π_in, π_out, κ, η, erm, prime_5, prime_2, hG, hη_lt,
    fun h => (task2_symLabelNoise_exact_excessRisk π_in π_out hG h).2.2,
    task2_symLabelNoise_erm_pac_bound prime_5 prime_2 (by omega) π_in π_out hG hη_lt
      (by omega) (ε := 1 / 2) (by norm_num) erm herm_mem herm_min⟩

/-- **Exact Premise-Matched Witness for `task2_symLabelNoise_leCam_lower_bound`.** -/
theorem witness_task2_symLabelNoise_leCam_lower_bound :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (η : ℝ≥0∞)
      (κ₁ κ₂ : Kernel (ZMod 5 × ZMod 5) (ZMod 2)),
      Nat.Prime 5 ∧ Nat.Prime 2 ∧ 0 < η ∧
      Task.GuardedSymmetricLabelNoise κ₁ (relabelFoldedTarget π_in π_out) η ∧
      Task.GuardedSymmetricLabelNoise κ₂
        (relabelFoldedTarget (Equiv.swap (π_in 0) (π_in (2 : ZMod 5)) * π_in) π_out) η ∧
      ((1 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ 2 * (1 - η.toReal) ^ 2) ≤ η.toReal * ((5 : ℝ) * (5 : ℝ)) ∧
      (∀ A : (Fin 1 → (ZMod 5 × ZMod 5) × ZMod 2) → (ZMod 5 × ZMod 5 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          max (StatLean.StatisticalLearning.sampleLaw
                ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁) 1
                {d | A d ≠ relabelFoldedTarget π_in π_out})
              (StatLean.StatisticalLearning.sampleLaw
                ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₂) 1
                {d | A d ≠ relabelFoldedTarget
                  (Equiv.swap (π_in 0) (π_in (2 : ZMod 5)) * π_in) π_out})) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let π₂ : Equiv.Perm (ZMod 5) := Equiv.swap (π_in 0) (π_in (2 : ZMod 5)) * π_in
  let η : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (by norm_num)
  have hη_le1 : η ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  let κ₁ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel
    (relabelFoldedTarget π_in π_out) η
  let κ₂ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel
    (relabelFoldedTarget π₂ π_out) η
  have hG₁ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelFoldedTarget π_in π_out) hη_le1
  have hG₂ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelFoldedTarget π₂ π_out) hη_le1
  have hsmall : ((1 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ 2 * (1 - η.toReal) ^ 2) ≤
      η.toReal * ((5 : ℝ) * (5 : ℝ)) := by
    rw [show η.toReal = 1 / 2 from ENNReal.toReal_ofReal (by norm_num)]; norm_num
  exact ⟨π_in, π_out, η, κ₁, κ₂, prime_5, prime_2, hη_pos, hG₁, hG₂, hsmall,
    fun A => (task2_symLabelNoise_leCam_lower_bound prime_5 prime_2 (by omega) le_rfl
      π_in π_out hG₁ hG₂ hη_pos hsmall A).1⟩


/-! ## Section 5: Predictive Dynamics, Softmax Calibration & Adversarial Robustness Witnesses -/

/-- **Exact Premise-Matched Witness for `empRidge_gd_exact_finiteSample_convergence`,
`empRidge_uniform_replaceOne_stability`, and `finiteSample_gd_endToEnd_task1`:**
concrete `p = 5`, `n = 2`, `wd = 1`, `η = 1 / 6`, replace-one datasets `S, S'` differing at
`i₀ = 0`, and their unique empirical ridge minimizers `W_S, W_S'` via
`existsUnique_empRidgeMinimizer`. -/
theorem witness_empRidge_gd_and_endToEnd_task1 :
    ∃ (π : Equiv.Perm (ZMod 5))
      (S S' : Fin 2 → (ZMod 5 × ZMod 5) × (ZMod 5 → ℝ))
      (W_S W_S' : ZMod 5 → Fin (2 * 5) → ℝ),
      (∀ c j, empRidgeGrad (fourierFeatureMap π) 1 S W_S c j = 0) ∧
      (∀ c j, empRidgeGrad (fourierFeatureMap π) 1 S' W_S' c j = 0) ∧
      (∀ t : ℕ,
        empRidgeLoss (fourierFeatureMap π) 1 S
          (empRidgeGDTrajectory (fourierFeatureMap π) (1 / 6) 1 S (fun _ _ => 0) (t + 1)) ≤
        empRidgeLoss (fourierFeatureMap π) 1 S
          (empRidgeGDTrajectory (fourierFeatureMap π) (1 / 6) 1 S (fun _ _ => 0) t)) ∧
      (Real.sqrt (frobNormSq (fun c j => W_S c j - W_S' c j)) ≤
        (2 * Real.sqrt (5 : ℝ) * (1 + Real.sqrt (5 : ℝ) / Real.sqrt 1)) / ((2 : ℝ) * 1)) ∧
      (∀ t : ℕ,
        popSqRisk (fourierFeatureMap π) (fun x c => if c = relabelTarget π x then 1 else 0)
            (empRidgeGDTrajectory (fourierFeatureMap π) (1 / 6) 1 S (fun _ _ => 0) t) ≤
          (3 / 2 : ℝ) *
            ((1 - (1 / 6 : ℝ) * 1) ^ t * frobNormSq (fun c j => (0 : ℝ) - W_S c j) +
             frobNormSq (fun c j => W_S c j - (1 / (1 + 1)) * fourierTask1Readout π c j) +
             ((1 : ℝ) / (1 + 1)) ^ 2)) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let S : Fin 2 → (ZMod 5 × ZMod 5) × (ZMod 5 → ℝ) :=
    fun _ => ((0, 0), oneHot (relabelTarget π (0, 0)))
  let S' : Fin 2 → (ZMod 5 × ZMod 5) × (ZMod 5 → ℝ) :=
    fun i => if i = 0 then ((1, 0), oneHot (relabelTarget π (1, 0))) else S i
  have hdiff : ∀ i : Fin 2, i ≠ 0 → S i = S' i := by
    intro i hi; simp [S', hi]
  have hS_y : ∀ i : Fin 2, ∑ c : ZMod 5, ((S i).2 c) ^ 2 ≤ 1 := by
    intro i; dsimp only [S]; exact le_of_eq (oneHot_l2Sq_norm _)
  have hS'_y : ∀ i : Fin 2, ∑ c : ZMod 5, ((S' i).2 c) ^ 2 ≤ 1 := by
    intro i; dsimp only [S', S]; split_ifs <;> exact le_of_eq (oneHot_l2Sq_norm _)
  obtain ⟨W_S, ⟨hopt, _⟩, _⟩ :=
    existsUnique_empRidgeMinimizer (n := 2) (by omega) (fourierFeatureMap π) zero_lt_one S
  obtain ⟨W_S', ⟨hopt', _⟩, _⟩ :=
    existsUnique_empRidgeMinimizer (n := 2) (by omega) (fourierFeatureMap π) zero_lt_one S'
  have hΦ : ∀ x : ZMod 5 × ZMod 5, ∑ j : Fin (2 * 5), (fourierFeatureMap π x j) ^ 2 ≤ (5 : ℝ) :=
    fun x => le_of_eq (fourierFeatureMap_normSq π x)
  have hconv := empRidge_gd_exact_finiteSample_convergence (n := 2) (by omega)
    (fourierFeatureMap π) (wd := 1) (R_sq := 5) (η := 1 / 6) zero_lt_one (by norm_num) hΦ
    (by norm_num) (by norm_num) S (fun _ _ => 0) W_S hopt
  have hstab := empRidge_uniform_replaceOne_stability (n := 2) (by omega)
    (fourierFeatureMap π) (wd := 1) (R_sq := 5) (B_y := 1) (η := 1 / 6) zero_lt_one (by norm_num)
    zero_le_one hΦ (by norm_num) (by norm_num) S S' 0 hdiff
    (fun i => by simpa using hS_y i) (fun i => by simpa using hS'_y i)
    W_S W_S' (fun _ _ => 0) hopt hopt'
  have hend := finiteSample_gd_endToEnd_task1 (p := 5) (n := 2) (by omega) π
    (wd := 1) (η := 1 / 6) zero_lt_one (by norm_num) (by norm_num) S S' 0 hdiff hS_y hS'_y
    (fun _ _ => 0) W_S W_S' hopt hopt'
  exact ⟨π, S, S', W_S, W_S', hopt, hopt', hconv.1, hstab.1.trans (by norm_num), hend.2.2⟩

/-- **Exact Premise-Matched Witness for `finiteSample_gd_endToEnd_task2`:**
concrete prime pair `(p = 5, q = 2)`, `n = 2`, `wd = 1`, `η = 1 / 6`, replace-one datasets
`S, S'` differing at `i₀ = 0`, and unique empirical ridge minimizers `W_S, W_S'`. -/
theorem witness_finiteSample_gd_endToEnd_task2 :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (S S' : Fin 2 → (ZMod 5 × ZMod 5) × (ZMod 2 → ℝ))
      (W_S W_S' : ZMod 2 → Fin (2 * 5) → ℝ),
      (∀ y j, empRidgeGrad (fourierFeatureMap π_in) 1 S W_S y j = 0) ∧
      (∀ y j, empRidgeGrad (fourierFeatureMap π_in) 1 S' W_S' y j = 0) ∧
      (∀ t : ℕ,
        frobNormSq (fun y j =>
          empRidgeGDTrajectory (fourierFeatureMap π_in) (1 / 6) 1 S (fun _ _ => 0) t y j -
            W_S y j) ≤
          (1 - (1 / 6 : ℝ) * 1) ^ t * frobNormSq (fun y j => (0 : ℝ) - W_S y j)) ∧
      (Real.sqrt (frobNormSq (fun y j => W_S y j - W_S' y j)) ≤
        (2 * Real.sqrt (5 : ℝ) * (1 + Real.sqrt (5 : ℝ) / Real.sqrt 1)) / ((2 : ℝ) * 1)) ∧
      (∀ t : ℕ,
        popSqRisk (fourierFeatureMap π_in)
            (fun x y => if y = relabelFoldedTarget π_in π_out x then 1 else 0)
            (empRidgeGDTrajectory (fourierFeatureMap π_in) (1 / 6) 1 S (fun _ _ => 0) t) ≤
          (3 / 2 : ℝ) *
            ((1 - (1 / 6 : ℝ) * 1) ^ t * frobNormSq (fun y j => (0 : ℝ) - W_S y j) +
             frobNormSq (fun y j => W_S y j - (1 / (1 + 1)) * fourierTask2Readout π_in π_out y j) +
             ((1 : ℝ) / (1 + 1)) ^ 2)) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let S : Fin 2 → (ZMod 5 × ZMod 5) × (ZMod 2 → ℝ) :=
    fun _ => ((0, 0), oneHot (relabelFoldedTarget π_in π_out (0, 0)))
  let S' : Fin 2 → (ZMod 5 × ZMod 5) × (ZMod 2 → ℝ) :=
    fun i => if i = 0 then ((1, 0), oneHot (relabelFoldedTarget π_in π_out (1, 0))) else S i
  have hdiff : ∀ i : Fin 2, i ≠ 0 → S i = S' i := by
    intro i hi; simp [S', hi]
  have hS_y : ∀ i : Fin 2, ∑ y : ZMod 2, ((S i).2 y) ^ 2 ≤ 1 := by
    intro i; dsimp only [S]; exact le_of_eq (oneHot_l2Sq_norm _)
  have hS'_y : ∀ i : Fin 2, ∑ y : ZMod 2, ((S' i).2 y) ^ 2 ≤ 1 := by
    intro i; dsimp only [S', S]; split_ifs <;> exact le_of_eq (oneHot_l2Sq_norm _)
  obtain ⟨W_S, ⟨hopt, _⟩, _⟩ :=
    existsUnique_empRidgeMinimizer (n := 2) (by omega) (fourierFeatureMap π_in) zero_lt_one S
  obtain ⟨W_S', ⟨hopt', _⟩, _⟩ :=
    existsUnique_empRidgeMinimizer (n := 2) (by omega) (fourierFeatureMap π_in) zero_lt_one S'
  have hend := finiteSample_gd_endToEnd_task2 (p := 5) (q := 2) (n := 2) (by omega)
    π_in π_out (wd := 1) (η := 1 / 6) zero_lt_one (by norm_num) (by norm_num) S S' 0 hdiff
    hS_y hS'_y (fun _ _ => 0) W_S W_S' hopt hopt'
  exact ⟨π_in, π_out, S, S', W_S, W_S', hopt, hopt', hend.1, hend.2.1, hend.2.2⟩

/-- **Exact Premise-Matched Witness for `lr_phase_diagram`:**
concrete `p = 5`, `Φ = fourierFeatureMap 1`, `P = fourierSymProj`, `wd = 1` (`μ = 2`),
instantiating all three learning-rate phases simultaneously: convergence at `η = 1 / 2 < 1`,
non-convergent boundary oscillation at `η = 1 = 2 / μ`, and divergence to `+∞` at `η = 2 > 1`. -/
theorem witness_lr_phase_diagram :
    ∃ (π : Equiv.Perm (ZMod 5)) (j₀ : Fin (2 * 5)),
      SpectralProjGram (fourierFeatureMap π) (fourierSymProj (p := 5)) 1 ∧
      Filter.Tendsto
        (fun t : ℕ =>
          |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 1 (fun _ _ => 0) t 0) j₀ -
            ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀|)
        Filter.atTop (nhds 0) ∧
      (∀ t : ℕ,
        |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) (2 / (1 + 1)) 1
            (fun _ _ => 0) t 0) j₀ -
          ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀| =
        |fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ -
          ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀|) ∧
      Filter.Tendsto
        (fun t : ℕ =>
          |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) 2 1 (fun _ _ => 0) t 0) j₀ -
            ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀|)
        Filter.atTop Filter.atTop := by
  let π : Equiv.Perm (ZMod 5) := 1
  let j₀ : Fin (2 * 5) := pairIdxEquiv 5 (0, 0)
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hdiag := lr_phase_diagram hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) zero_le_one (fun _ _ => 0)
  have hP0 : fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ = 0 := by
    unfold fourierSymProj; dsimp only; split_ifs <;> ring
  have hne : fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ ≠
      ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀ := by
    rw [hP0]
    unfold fourierTask1Readout
    simp only [j₀, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, fourierAngle_zero_fin,
      Real.cos_zero, mul_one]
    norm_num
  have hconv := (hdiag.1 (1 / 2) (by norm_num) (by norm_num)).2.2 0 j₀
  have hosc := fun t => (hdiag.2.1 t 0 j₀).1
  have hdiv := (hdiag.2.2 2 (by norm_num)).2 0 j₀ hne
  exact ⟨π, j₀, hG, hconv, hosc, hdiv⟩

/-- **Exact Premise-Matched Witness for `spectral_gd_converges_of_lr_stable`:**
concrete `p = 5`, `Φ = fourierFeatureMap 1`, `P = fourierSymProj`, `α = 1`, `wd = 1`,
stable step size `η = 1 / 2 < 2 / (1 + 1)`, certifying convergence `|e(t)| → 0`. -/
theorem witness_spectral_gd_lr_stable_conv :
    ∃ (π : Equiv.Perm (ZMod 5)) (wd η : ℝ) (j₀ : Fin (2 * 5)),
      SpectralProjGram (fourierFeatureMap π) (fourierSymProj (p := 5)) 1 ∧
      0 ≤ wd ∧
      0 < η ∧
      η < 2 / (1 + wd) ∧
      Filter.Tendsto
        (fun t : ℕ =>
          |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t 0) j₀ -
            ((1 : ℝ) / (1 + wd)) * fourierTask1Readout π 0 j₀|)
        Filter.atTop (nhds 0) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let j₀ : Fin (2 * 5) := pairIdxEquiv 5 (0, 0)
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hconv := spectral_gd_converges_of_lr_stable hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) (wd := 1) (η := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ => 0) 0 j₀
  exact ⟨π, 1, 1 / 2, j₀, hG, by norm_num, by norm_num, by norm_num, hconv⟩

/-- **Exact Premise-Matched Witness for `spectral_gd_diverges_of_lr_unstable`:**
concrete `p = 5`, `Φ = fourierFeatureMap 1`, `P = fourierSymProj`, `α = 1`, `wd = 1`,
unstable step size `η = 2 > 2 / (1 + 1)`, certifying exponential divergence `|e(t)| → +∞`. -/
theorem witness_spectral_gd_lr_unstable_div :
    ∃ (π : Equiv.Perm (ZMod 5)) (wd η : ℝ) (j₀ : Fin (2 * 5)),
      SpectralProjGram (fourierFeatureMap π) (fourierSymProj (p := 5)) 1 ∧
      0 ≤ wd ∧
      2 / (1 + wd) < η ∧
      fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ ≠
        ((1 : ℝ) / (1 + wd)) * fourierTask1Readout π 0 j₀ ∧
      Filter.Tendsto
        (fun t : ℕ =>
          |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) η wd (fun _ _ => 0) t 0) j₀ -
            ((1 : ℝ) / (1 + wd)) * fourierTask1Readout π 0 j₀|)
        Filter.atTop Filter.atTop := by
  let π : Equiv.Perm (ZMod 5) := 1
  let j₀ : Fin (2 * 5) := pairIdxEquiv 5 (0, 0)
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hP0 : fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ = 0 := by
    unfold fourierSymProj; dsimp only; split_ifs <;> ring
  have hne : fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ ≠
      ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀ := by
    rw [hP0]
    unfold fourierTask1Readout
    simp only [j₀, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, fourierAngle_zero_fin,
      Real.cos_zero, mul_one]
    norm_num
  have hdiv := spectral_gd_diverges_of_lr_unstable hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) (wd := 1) (η := 2)
    (by norm_num) (by norm_num) (fun _ _ => 0) 0 j₀ hne
  exact ⟨π, 1, 2, j₀, hG, by norm_num, by norm_num, hne, hdiv⟩

/-- **Exact Premise-Matched Witness for `wd_three_regime_phase_diagram` and
`wd_goldilocks_zero_error_task1_task2`:** concrete `(p = 5, q = 2)` certifying all three
weight-decay regimes (`wd = 0` null-space persistence, Goldilocks `wd = 1 / 2 ∈ (0, 1)` exact
zero-error classification on BOTH Task 1 & Task 2 at `η = 1 / 2, t = 2`, and `wd → ∞` shrinkage
to `0`). -/
theorem witness_wd_three_regime_phase_diagram :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)) (η wd : ℝ) (t : ℕ),
      0 < wd ∧
      wd < 1 ∧
      Real.log 2 / (η * (1 + wd)) < (t : ℝ) ∧
      Filter.Tendsto (fun w : ℝ => (1 : ℝ) / (1 + w)) Filter.atTop (nhds 0) ∧
      (∀ x : ZMod 5 × ZMod 5, ∀ c : ZMod 5, c ≠ relabelTarget π_in x →
        spectralPred (fourierFeatureMap π_in)
          (spectralGDTrajectory (fourierFeatureMap π_in)
            (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x c <
        spectralPred (fourierFeatureMap π_in)
          (spectralGDTrajectory (fourierFeatureMap π_in)
            (fun z c' => if c' = relabelTarget π_in z then 1 else 0) η wd (fun _ _ => 0) t) x
          (relabelTarget π_in x)) ∧
      (∀ x : ZMod 5 × ZMod 5, ∀ y : ZMod 2, y ≠ relabelFoldedTarget π_in π_out x →
        spectralPred (fourierFeatureMap π_in)
          (spectralGDTrajectory (fourierFeatureMap π_in)
            (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0) η wd
            (fun _ _ => 0) t) x y <
        spectralPred (fourierFeatureMap π_in)
          (spectralGDTrajectory (fourierFeatureMap π_in)
            (fun z y' => if y' = relabelFoldedTarget π_in π_out z then 1 else 0) η wd
            (fun _ _ => 0) t) x (relabelFoldedTarget π_in π_out x)) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let η : ℝ := 1 / 2
  let wd : ℝ := 1 / 2
  have hG := fourierFeatureMap_isSpectralProjGram π_in
  have hwd3 := wd_three_regime_phase_diagram hG (fourierTask1Readout_proj π_in)
    (fourierTask1Readout_realizes π_in)
  have ht_cls : Real.log 2 / (η * (1 + wd)) < ((2 : ℕ) : ℝ) := by
    have hlog := log_two_lt_one
    norm_num [η, wd]
    linarith
  have hgold := wd_goldilocks_zero_error_task1_task2 π_in π_in π_out
    (by norm_num [wd]) (by norm_num [wd]) (by norm_num [η]) (by norm_num [η, wd]) 2 ht_cls
  exact ⟨π_in, π_out, η, wd, 2, by norm_num [wd], by norm_num [wd], ht_cls,
    hwd3.2.2.2.2, hgold.2.2.1, hgold.2.2.2⟩

/-- **Exact Premise-Matched Witness for `spectral_gd_nullspace_decays_of_wd_pos`:**
concrete `p = 5`, `Φ = fourierFeatureMap 1`, `P = fourierSymProj`, `α = 1`, strictly positive
weight decay `wd = 1 / 2 > 0`, `η = 1 / 2` (`η * (1 + wd) = 3 / 4 < 1`), certifying exponential
decay to `0` of a nonzero initial null-space component `W₀ = 1` at `j₀ = pairIdxEquiv 5 (0, 1)`. -/
theorem witness_spectral_gd_wd_pos_nullspace_decay :
    ∃ (π : Equiv.Perm (ZMod 5)) (wd η : ℝ) (W₀ : ZMod 5 → Fin (2 * 5) → ℝ) (j₀ : Fin (2 * 5)),
      SpectralProjGram (fourierFeatureMap π) (fourierSymProj (p := 5)) 1 ∧
      0 < wd ∧
      0 < η ∧
      η * (1 + wd) < 1 ∧
      Filter.Tendsto
        (fun t : ℕ =>
          |spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) η wd W₀ t 0 j₀ -
            fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) η wd W₀ t 0) j₀|)
        Filter.atTop (nhds 0) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let W₀ : ZMod 5 → Fin (2 * 5) → ℝ := fun _ _ => 1
  let j₀ : Fin (2 * 5) := pairIdxEquiv 5 (0, 1)
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hdec := spectral_gd_nullspace_decays_of_wd_pos hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) (wd := 1 / 2) (η := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) W₀ 0 j₀
  exact ⟨π, 1 / 2, 1 / 2, W₀, j₀, hG, by norm_num, by norm_num, by norm_num, hdec⟩

/-- **Exact Premise-Matched Witness for `wd_signal_margin_collapses_of_large_wd`:**
concrete `p = 5`, `Φ = fourierFeatureMap 1`, `P = fourierSymProj`, `α = 1`, `τ = 1 / 4`,
`wd = 4 > 1 * (1 / (1 / 4) - 1) = 3`, certifying logit-margin / signal-amplitude collapse
`1 / (1 + wd) < 1 / 4`, Frobenius norm shrinkage `≤ (1 / 4)² ‖W*‖_F²`, and asymptotic collapse
`1 / (1 + wd) → 0` as `wd → ∞`. -/
theorem witness_wd_large_signal_collapse :
    ∃ (π : Equiv.Perm (ZMod 5)) (τ wd : ℝ),
      SpectralProjGram (fourierFeatureMap π) (fourierSymProj (p := 5)) 1 ∧
      0 < τ ∧
      τ < 1 ∧
      (1 : ℝ) * (1 / τ - 1) < wd ∧
      (1 : ℝ) / (1 + wd) < τ ∧
      frobNormSq (fun c j => ((1 : ℝ) / (1 + wd)) * fourierTask1Readout π c j) ≤
        τ ^ 2 * frobNormSq (fourierTask1Readout π) ∧
      Filter.Tendsto (fun wd' : ℝ => (1 : ℝ) / (1 + wd')) Filter.atTop (nhds 0) := by
  let π : Equiv.Perm (ZMod 5) := 1
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hcol := wd_signal_margin_collapses_of_large_wd hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) (τ := 1 / 4) (wd := 4)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨π, 1 / 4, 4, hG, by norm_num, by norm_num, by norm_num, hcol.1, hcol.2.1, hcol.2.2⟩

/-- **Exact Premise-Matched Witness for `init_scale_phase_diagram`:**
concrete prime pair `(p = 5, q = 2)` with `η = 1 / 2`, `a_lo = 1 / 4`, `a_hi = 1 / 2`,
`ε = 1 / 4`, instantiating the small-init saddle-escape → feature-learning grokking transition,
exact critical-init fixed point, and NTK additive MSE floors on BOTH Task 1 and Task 2. -/
theorem witness_init_scale_phase_diagram :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (st₀ : TwoLayerFactorState (Fin 5)),
      st₀ = nonUniformBalancedInit 5 (1 / 4) (1 / 2) ∧
      (∀ x : ZMod 5 × ZMod 5,
        (∑ i : Fin (2 * 5), balancedFourierHidden π_in st₀ x i * fourierFeatureMap π_in x i) /
        (Real.sqrt (∑ i : Fin (2 * 5), (balancedFourierHidden π_in st₀ x i) ^ 2) *
          Real.sqrt (∑ i : Fin (2 * 5), (fourierFeatureMap π_in x i) ^ 2)) < 1) ∧
      (∀ t : ℕ,
        Nat.ceil (Real.log (Real.sqrt (1 / 2) / (1 / 4 : ℝ)) / Real.log (1 + (1 / 2 : ℝ) / 2)) +
          1 + Nat.ceil (Real.log (1 / (2 * (1 / 4 : ℝ))) / (1 / 2 : ℝ)) ≤ t →
        ∀ x : ZMod 5 × ZMod 5, ∀ c : ZMod 5, c ≠ relabelTarget π_in x →
          balancedFourierLogits π_in (twoLayerFactorGDTrajectory (1 / 2) (fun _ => 1) st₀ t) x c <
          balancedFourierLogits π_in (twoLayerFactorGDTrajectory (1 / 2) (fun _ => 1) st₀ t) x
            (relabelTarget π_in x)) ∧
      (∀ u v : ZMod 5 → ZMod 5 → ℝ,
        ((5 : ℝ) - 1) / (5 : ℝ) ≤
          (1 / (5 : ℝ) ^ 2) * ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ c : ZMod 5,
            (u c a + v c b - oneHot (relabelTarget π_in (a, b)) c) ^ 2) ∧
      (∀ u v : ZMod 2 → ZMod 5 → ℝ,
        1 / (4 * (5 : ℝ) ^ 2) ≤
          (1 / (5 : ℝ) ^ 2) * ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ y : ZMod 2,
            (u y a + v y b - oneHot (relabelFoldedTarget π_in π_out (a, b)) y) ^ 2) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let st₀ : TwoLayerFactorState (Fin 5) := nonUniformBalancedInit 5 (1 / 4) (1 / 2)
  have hdiag := init_scale_phase_diagram (p := 5) (q := 2) (by omega) (by omega) (by omega)
    π_in π_in π_out (η := 1 / 2) (a_lo := 1 / 4) (a_hi := 1 / 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨π_in, π_out, st₀, rfl, hdiag.1, fun t ht => (hdiag.2.2.1 t ht).2,
    hdiag.2.2.2.2.1, hdiag.2.2.2.2.2⟩

/-- **Exact Premise-Matched Witness for `zeroOne_le_softmaxCE_div_log2` and
`popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype`:** concrete `ZMod 5` Task-1 Fourier `QuadMLP`
classifier under `iidExampleLaw 5 1`, certifying both pointwise and population Softmax-CE → `0-1`
surrogate calibration (plus exact tightness at `0` logits on `ZMod 2`). -/
theorem witness_softmaxCE_calibration :
    ∃ (π : Equiv.Perm (ZMod 5)) (θ : QuadMLP 5 (4 * 5))
      (P : Measure ((ZMod 5 × ZMod 5) × ZMod 5)),
      θ = fourierQuadMLP π ∧
      P = iidExampleLaw 5 π ∧
      IsProbabilityMeasure P ∧
      (∀ x : ZMod 5 × ZMod 5, ∀ y : ZMod 5,
        strictZeroOneLoss (quadLogits θ x) y ≤ softmaxCELoss (quadLogits θ x) y / Real.log 2) ∧
      StatLean.StatisticalLearning.risk P
          (fun g xy => strictZeroOneLoss (g xy.1) xy.2) (quadLogits θ) ≤
        StatLean.StatisticalLearning.risk P
          (fun g xy => softmaxCELoss (g xy.1) xy.2) (quadLogits θ) / Real.log 2 ∧
      strictZeroOneLoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) =
        softmaxCELoss (fun _ : ZMod 2 => (0 : ℝ)) (0 : ZMod 2) / Real.log 2 := by
  let π : Equiv.Perm (ZMod 5) := 1
  let θ := fourierQuadMLP π
  let P := iidExampleLaw 5 π
  have hP : IsProbabilityMeasure P := instIsProbabilityMeasureIidExampleLaw π
  have hpt : ∀ x y, strictZeroOneLoss (quadLogits θ x) y ≤
      softmaxCELoss (quadLogits θ x) y / Real.log 2 :=
    fun x y => zeroOne_le_softmaxCE_div_log2 (quadLogits θ x) y
  have hpop := popZeroOneRisk_le_popSoftmaxCE_div_log2_fintype P (quadLogits θ)
  have htight := zeroOne_le_softmaxCE_div_log2_tight.1
  exact ⟨π, θ, P, rfl, rfl, hP, hpt, hpop, htight⟩

/-- Existence of a constructive `ℓ₂`-norm-`√2` adversarial perturbation forcing
`strictZeroOneLoss = 1`. -/
def HasSqrt2Attack {p : ℕ} [NeZero p] {Y : Type*}
    (g : (ZMod p → ℝ) → (ZMod p → ℝ) → (Y → ℝ)) (a b : ZMod p) (target : Y) : Prop :=
  ∃ δ_a δ_b : ZMod p → ℝ,
    l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
    strictZeroOneLoss (g (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)) target = 1

/-- **Exact Premise-Matched Witness for `fourier_circuit_robustness_bracket_task1` and
`fourier_circuit_robustness_bracket_task2`:** concrete prime pair `(p = 5, q = 2)` instantiating
both certified `ℓ₂` robust radii (`1 / (50 √5)` and `1 / (50 (⌊5/2⌋ + 1) √5)`) and constructive
`√2` adversarial attacks on `fourierQuadMLP`. -/
theorem witness_adversarial_robustness_brackets :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (θ : QuadMLP 5 (4 * 5)) (a b : ZMod 5),
      θ = fourierQuadMLP π_in ∧
      (∀ δ_a δ_b : ZMod 5 → ℝ,
        l2NormVec δ_a ≤ 1 / (50 * Real.sqrt (5 : ℝ)) →
        l2NormVec δ_b ≤ 1 / (50 * Real.sqrt (5 : ℝ)) →
        strictZeroOneLoss
          (quadLogitsVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelTarget π_in (a, b)) = 0) ∧
      HasSqrt2Attack (quadLogitsVec θ) a b (relabelTarget π_in (a, b)) ∧
      (∀ δ_a δ_b : ZMod 5 → ℝ,
        l2NormVec δ_a ≤ 1 / (50 * ((5 / 2 + 1 : ℕ) : ℝ) * Real.sqrt (5 : ℝ)) →
        l2NormVec δ_b ≤ 1 / (50 * ((5 / 2 + 1 : ℕ) : ℝ) * Real.sqrt (5 : ℝ)) →
        strictZeroOneLoss
          (foldModHead 5 2 π_in π_out
            (quadLogitsVec θ (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
          (relabelFoldTarget 5 2 π_in π_out (a, b)) = 0) ∧
      HasSqrt2Attack (fun u v => foldModHead 5 2 π_in π_out (quadLogitsVec θ u v)) a b
        (relabelFoldTarget 5 2 π_in π_out (a, b)) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have hbr1 := fourier_circuit_robustness_bracket_task1 (p := 5) (by omega) π_in 0 1
  have hbr2 := fourier_circuit_robustness_bracket_task2 (p := 5) (q := 2) (by omega) (by omega)
    π_in π_out 0 1
  exact ⟨π_in, π_out, fourierQuadMLP π_in, 0, 1, rfl, hbr1.1, hbr1.2, hbr2.1, hbr2.2⟩

/-! ## Section 6: Expanded Assumptions Witnesses (`ExpandedAssumptions`) -/

/-- **Exact Premise-Matched Witness for Adversarial Online Halving & `p - 3` Minimax Lower Bound:**
concrete prime pair `(p = 5, q = 2)` (`4 ≤ 5`) exhibiting realizable adversarial sequences
`seq₁, seq₂` certifying `task1_online_adversarial_mistake_bound`,
`task2_online_adversarial_mistake_bound`, and `task1_advOnline_minimaxRegret_ge` (`≥ 5 - 3 = 2`)
on `Objects.AdvOnlineSetup`. -/
theorem witness_online_adversarial_halving_and_minimax :
    ∃ (seq₁ : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5)
      (seq₂ : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 2),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset 5) (task1HypothesisFinset_nonempty 5)) seq₁ ≤
        Nat.log 2 (Nat.factorial 5 / Nat.totient 5) ∧
      onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset 5 2) (foldedHypothesisFinset_nonempty 5 2)) seq₂ ≤
        Nat.log 2 ((Nat.factorial 5 * Nat.factorial 2) / 2) ∧
      ENNReal.ofReal ((5 - 3 : ℕ) : ℝ) ≤
        minimaxRegret (realizableAdvOnlineSetup (task1HypothesisFinset 5)) Set.univ (5 - 3) := by
  let seq₁ : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 5 :=
    fun t => if t = 0 then ((0, 1), relabelTarget (p := 5) 1 (0, 1))
             else ((1, 2), relabelTarget (p := 5) 1 (1, 2))
  let seq₂ : Fin 2 → (ZMod 5 × ZMod 5) × ZMod 2 :=
    fun t => if t = 0 then ((0, 1), relabelFoldedTarget (p := 5) (qMod := 2) 1 1 (0, 1))
             else ((1, 2), relabelFoldedTarget (p := 5) (qMod := 2) 1 1 (1, 2))
  have hreal₁ : ∃ f ∈ relabelHypothesisClass 5, ∀ t : Fin 2, f (seq₁ t).1 = (seq₁ t).2 := by
    refine ⟨relabelTarget (p := 5) 1, ⟨1, rfl⟩, fun t => ?_⟩
    fin_cases t <;> rfl
  have hreal₂ : ∃ f ∈ foldedHypothesisClass 5 2, ∀ t : Fin 2, f (seq₂ t).1 = (seq₂ t).2 := by
    refine ⟨relabelFoldedTarget (p := 5) (qMod := 2) 1 1, ⟨(1, 1), rfl⟩, fun t => ?_⟩
    fin_cases t <;> rfl
  have hm₁ := (task1_online_adversarial_mistake_bound 5 seq₁ hreal₁).2.1
  have hm₂ := (task2_online_adversarial_mistake_bound prime_5 prime_2 (by omega) seq₂ hreal₂).2.1
  have hreg := task1_advOnline_minimaxRegret_ge 5 (by omega)
  exact ⟨seq₁, seq₂, prime_5, prime_2, hm₁, hm₂, hreg⟩

/-- **Exact Premise-Matched Witness for `task1_blockMixing_pac_bound` and
`task1_blockMixing_exact_recovery_bound`:** concrete `p = 5`, block correlation length `τ = 2`,
sample size `n = 400`, instantiating a genuinely non-IID `blockCorrelatedLaw` satisfying
`BlockIndependent`, `¬ Sampling.IID`, and both non-IID PAC and exact-recovery bounds
(`n / τ = 200 ≥ 8 * 5 * log (4 * 5 / (1/2))`). -/
theorem witness_blockMixing_task1_pac :
    ∃ (π : Equiv.Perm (ZMod 5))
      (S : BatchSampling (ZMod 5 × ZMod 5) (ZMod 5) 400),
      BlockIndependent (iidExampleLaw 5 π) 2 (by omega) S ∧
      ¬ Sampling.IID (iidExampleLaw 5 π) S ∧
      8 * (5 : ℝ) * Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ ((400 / 2 : ℕ) : ℝ) ∧
      S {d | ∃ f ∈ relabelHypothesisClass 5, (∀ i : Fin 400, f (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < disagreeFrac f (relabelTarget π)} ≤
        ENNReal.ofReal
          ((((Nat.factorial 5 / Nat.totient 5 : ℕ) : ℝ)) *
            Real.exp (-((400 / 2 : ℕ) : ℝ) * (1 / 2 : ℝ))) ∧
      S {d | ∃ f ∈ relabelHypothesisClass 5, f ≠ relabelTarget π ∧
          ∀ i : Fin 400, f (d i).1 = (d i).2} ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let S := blockCorrelatedLaw (iidExampleLaw 5 π) 400 2 (by omega)
  have hblk : BlockIndependent (iidExampleLaw 5 π) 2 (by omega) S :=
    blockCorrelatedLaw_blockIndependent (iidExampleLaw 5 π) 400 2 (by omega)
  let A : Set ((ZMod 5 × ZMod 5) × ZMod 5) := {((0, 0), relabelTarget π (0, 0))}
  have hA_eq : iidExampleLaw 5 π A = (1 : ℝ≥0∞) / 25 := by
    rw [iidExampleLaw_eq_map, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun x : ZMod 5 × ZMod 5 => (x, relabelTarget π x)) ⁻¹' A = {((0 : ZMod 5), 0)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, A]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
    rw [hpre, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _),
      Fintype.card_prod, ZMod.card]
    norm_num
  have hnot_iid : ¬ Sampling.IID (iidExampleLaw 5 π) S :=
    blockCorrelatedLaw_not_iid (ρ := iidExampleLaw 5 π) (n := 400) (τ := 2)
      (by omega) (by omega) (A := A) (measurableSet_singleton _)
      (by rw [hA_eq]; exact ENNReal.div_pos one_ne_zero (by norm_num))
      (by rw [hA_eq]; exact ENNReal.div_lt_of_lt_mul (by norm_num))
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog4 : Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) < (4 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.7) (k := 4) (by norm_num) (by norm_num) he27 (by omega)
      (by norm_num)
  have hsample : 8 * (5 : ℝ) * Real.log (4 * (5 : ℝ) / (1 / 2 : ℝ)) ≤ ((400 / 2 : ℕ) : ℝ) := by
    norm_num at hlog4 ⊢
    linarith
  have hpac1 := task1_blockMixing_pac_bound (p := 5) (n := 400) (τ := 2) (by omega) π hblk (1 / 2)
  have hexact1 := task1_blockMixing_exact_recovery_bound (p := 5) (n := 400) (τ := 2)
    (by omega) (by omega) π hblk (by norm_num) (by norm_num) hsample
  exact ⟨π, S, hblk, hnot_iid, hsample, hpac1, hexact1⟩

/-- **Exact Premise-Matched Witness for `task2_blockMixing_pac_bound`:**
concrete prime pair `(p = 5, q = 2)`, block correlation length `τ = 2`, sample size `n = 400`,
instantiating a genuinely non-IID Task-2 `blockCorrelatedLaw` satisfying `BlockIndependent`
and the non-IID Task-2 PAC bound. -/
theorem witness_blockMixing_task2_pac :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2))
      (S : BatchSampling (ZMod 5 × ZMod 5) (ZMod 2) 400),
      Nat.Prime 5 ∧
      Nat.Prime 2 ∧
      BlockIndependent (foldedIidExampleLaw 5 2 π_in π_out) 2 (by omega) S ∧
      S {d | ∃ f ∈ foldedHypothesisClass 5 2, (∀ i : Fin 400, f (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
        ENNReal.ofReal
          ((((Nat.factorial 5 * Nat.factorial 2) / 2 : ℕ) : ℝ) *
            Real.exp (-((400 / 2 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let S := blockCorrelatedLaw (foldedIidExampleLaw 5 2 π_in π_out) 400 2 (by omega)
  have hblk : BlockIndependent (foldedIidExampleLaw 5 2 π_in π_out) 2 (by omega) S :=
    blockCorrelatedLaw_blockIndependent (foldedIidExampleLaw 5 2 π_in π_out) 400 2 (by omega)
  have hpac2 := task2_blockMixing_pac_bound (p := 5) (q := 2) (n := 400) (τ := 2)
    prime_5 prime_2 (by omega) (by omega) π_in π_out hblk (1 / 2)
  exact ⟨π_in, π_out, S, prime_5, prime_2, hblk, hpac2⟩

/-- **Exact Premise-Matched Witness for `task1_familySetup_phase_transition`:**
concrete supercritical scaling schedule `n_sup p = p * p` and subcritical schedule `n_sub p = 1`,
certifying `Filter.Tendsto ... (nhds 0)` on `Objects.FamilySetup ℕ` (`task1FamilySetup`) and
persistent minimax error `≥ 1 / 4` (with `¬ Tendsto ... (nhds 0)`) in the subcritical regime. -/
theorem witness_scaling_law_phase_transition :
    ∃ (n_sup n_sub : ℕ → ℕ) (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1))),
      Filter.Tendsto (familyClassRiskCurve (task1FamilySetup n_sup πs))
          (task1FamilySetup n_sup πs).indexFilter (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sup p))
          (task1FamilySetup n_sup πs).indexFilter (nhds 0) ∧
      (∀ᶠ p : ℕ in (task1FamilySetup n_sub πs).indexFilter,
        ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n_sub p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sub p))
          (task1FamilySetup n_sub πs).indexFilter (nhds 0) := by
  let n_sup : ℕ → ℕ := fun p => p * p
  let n_sub : ℕ → ℕ := fun _ => 1
  let πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1)) := fun _ => 1
  have hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n_sup p : ℝ) ∧ n_sup p ≤ p * p := by
    refine Filter.eventually_atTop.mpr ⟨2304, fun p hp => ⟨?_, le_rfl⟩⟩
    have hpR : (2304 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h4p : 4 * (p : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ 3 := by
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by linarith
      calc 4 * (p : ℝ) * (p : ℝ)
          ≤ (p : ℝ) * (p : ℝ) * (p : ℝ) := by
            have hpp : 0 ≤ (p : ℝ) * (p : ℝ) := mul_nonneg (le_of_lt hp_pos) (le_of_lt hp_pos)
            nlinarith
        _ = (p : ℝ) ^ 3 := by ring
    have hlog3 : Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ 3 * Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h4p
      rw [Real.log_pow] at h1
      simpa using h1
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hlog_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
      have hlp : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
        rw [← hsq, Real.log_pow]; norm_num
      have hle := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have h48_le : (48 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [show (48 : ℝ) = Real.sqrt 2304 by
        rw [show (2304 : ℝ) = 48 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hpR
    have h48sq : 48 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      calc 48 * Real.sqrt (p : ℝ)
          ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right h48_le (le_of_lt hsqrt_pos)
        _ = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
    have h8log : 8 * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (p : ℝ) := by linarith
    dsimp only [n_sup]
    push_cast
    nlinarith
  have hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n_sub p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨17, fun p hp => ?_⟩
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 < (16 : ℝ) := by
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 2 := pow_lt_pow_left₀ he3 (Real.exp_nonneg 1) (by norm_num)
        _ < 16 := by norm_num
    have hlog16 : (2 : ℝ) < Real.log (16 : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos 2) hexp2
      rwa [Real.log_exp] at h
    have h16le : (16 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ p - 1 by omega)
    have hlogp : (2 : ℝ) < Real.log ((p - 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hlog16 (Real.log_le_log (by norm_num) h16le)
    have hp17 : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    dsimp only [n_sub]
    push_cast
    nlinarith
  have hpt := task1_familySetup_phase_transition n_sup n_sub πs hsuper hsub
  exact ⟨n_sup, n_sub, πs, hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2⟩

/-- **Exact Premise-Matched Witness for `transfer_adaptSetup_zero_risk`,
`transfer_beats_scratch_task2`, and `transfer_beats_scratch_unbounded_ratio`:**
concrete prime pair `(p = 97, q = 2)`, `δ = 1 / 10`, `n = 12`
(`4 * log 20 < 12 < (97 / 16) * log 97`), exhibiting a consistent Task 1 → Task 2 transfer ERM
achieving failure probability `≤ 1 / 10` at the exact sample size where EVERY from-scratch
Task-2 algorithm incurs worst-case error `≥ 1 / 4`, zero `Objects.AdaptSetup` risk, plus
unbounded separation ratio `M = 100`. -/
theorem witness_transfer_adaptContext_beats_scratch :
    ∃ (π_in : Equiv.Perm (ZMod 97)) (π_out : Equiv.Perm (ZMod 2))
      (erm_tr : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2)),
      Nat.Prime 97 ∧
      Nat.Prime 2 ∧
      (2 : ℝ) * (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 10 : ℝ)) ≤ ((12 : ℕ) : ℝ) ∧
      ((12 : ℕ) : ℝ) ≤ (97 : ℝ) / 16 * Real.log (97 : ℝ) ∧
      (foldedWithoutReplacementLaw 97 2 π_in π_out 12
          {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal (1 / 10 : ℝ)) ∧
      (∀ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod 97),
            foldedIidDatasetLaw 97 2 π_in' π_out 12
              {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      (adaptEnnRisk (transferAdaptSetup 97 2 π_in π_out 12)
          (Architectures.foldModMatrix 97 2 π_in π_out) = 0 ∧
        ∀ᶠ p : ℕ in Filter.atTop,
          (100 : ℝ) * ((2 : ℝ) * (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 10 : ℝ))) <
            (p : ℝ) / 16 * Real.log (p : ℝ)) := by
  let π_in : Equiv.Perm (ZMod 97) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let erm_tr : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2) :=
    fun d =>
      if h : ∃ f ∈ transferHypothesisClass 97 2 π_in, ∀ i : Fin 12, f (d i).1 = (d i).2 then
        Classical.choose h
      else relabelFoldedTarget π_in 1
  have herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass 97 2 π_in := by
    intro d; dsimp only [erm_tr]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact ⟨1, rfl⟩
  have herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2 := by
    intro d hd
    have hex : ∃ f ∈ transferHypothesisClass 97 2 π_in, ∀ i : Fin 12, f (d i).1 = (d i).2 :=
      ⟨relabelFoldedTarget π_in π_out, ⟨π_out, rfl⟩, fun i => (hd i).symm⟩
    intro i
    simp only [erm_tr, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2 i
  have he2718 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog20 : Real.log ((2 : ℝ) / (1 / 10 : ℝ)) < (3 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.718) (k := 3) (by norm_num) (by norm_num) he2718 (by omega)
      (by norm_num)
  have hn_tr : (2 : ℝ) * (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 10 : ℝ)) ≤ ((12 : ℕ) : ℝ) := by
    norm_num at hlog20 ⊢
    linarith
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp4 : Real.exp 4 < (97 : ℝ) := by
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ he3 (Real.exp_nonneg 1) (by norm_num)
      _ < 97 := by norm_num
  have hlog97 : (4 : ℝ) < Real.log (97 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 4) hexp4
    rwa [Real.log_exp] at h
  have hn_sc : ((12 : ℕ) : ℝ) ≤ (97 : ℝ) / 16 * Real.log (97 : ℝ) := by
    norm_num
    linarith
  have hbeats_wor := (transfer_beats_scratch_task2 prime_97 prime_2 (by omega) (by omega)
    π_in π_out (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
    (fun _ => relabelFoldedTarget 1 1)).2.2.1
  have hbeats_sc :
      ∀ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2),
        ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod 97),
            foldedIidDatasetLaw 97 2 π_in' π_out 12
              {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out} := fun A_scratch =>
    (transfer_beats_scratch_task2 prime_97 prime_2 (by omega) (by omega)
      π_in π_out (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
      A_scratch).2.2.2.2.2.1
  have hzero := (transfer_adaptSetup_zero_risk (p := 97) (q := 2) (by omega) π_in π_out 12).2.2.1
  have hunb := transfer_beats_scratch_unbounded_ratio 2 (1 / 10 : ℝ) 100
  exact ⟨π_in, π_out, erm_tr, prime_97, prime_2, hn_tr, hn_sc, hbeats_wor, hbeats_sc,
    ⟨hzero, hunb⟩⟩

/-- Simultaneous WoR & IID transfer upper bounds (`≤ δ`) and from-scratch minimax lower bounds
(`≥ 1/4`) at sample size `n` on `(p, q_out)`. -/
def TransferBeatsScratchSampleBounds (p q_out n : ℕ) [NeZero p] [NeZero q_out]
    (δ : ℝ) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q_out))
    (erm_tr : (Fin n → (ZMod p × ZMod p) × ZMod q_out) → (ZMod p × ZMod p → ZMod q_out)) : Prop :=
  (foldedWithoutReplacementLaw p q_out π_in π_out n
      {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
  (foldedIidDatasetLaw p q_out π_in π_out n
      {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
  (∀ A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q_out) → (ZMod p × ZMod p → ZMod q_out),
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π_in' : Equiv.Perm (ZMod p),
        foldedWithoutReplacementLaw p q_out π_in' π_out n
          {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
  (∀ A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q_out) → (ZMod p × ZMod p → ZMod q_out),
    ENNReal.ofReal (1 / 4) ≤
      ⨆ π_in' : Equiv.Perm (ZMod p),
        foldedIidDatasetLaw p q_out π_in' π_out n
          {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out})

/-- **Exact Premise-Matched Witness for `transfer_beats_scratch_sample_separation`:**
concrete prime pair `(p = 97, q = 2)` (`17 ≤ 97`), `δ = 1 / 10`, `n = 12` under the gauge-fixed
Stage-1 backbone precondition (exact `π_in`), directly invoking
`transfer_beats_scratch_sample_separation` to certify BOTH WoR and IID transfer upper bounds
(`≤ 1 / 10`) alongside BOTH WoR and IID from-scratch minimax lower bounds (`≥ 1 / 4`). -/
theorem witness_transfer_beats_scratch_sample_sep :
    ∃ (π_in : Equiv.Perm (ZMod 97)) (π_out : Equiv.Perm (ZMod 2))
      (erm_tr : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2)),
      Nat.Prime 97 ∧
      Nat.Prime 2 ∧
      2 < 97 ∧
      17 ≤ 97 ∧
      (2 : ℝ) * (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 10 : ℝ)) ≤ ((12 : ℕ) : ℝ) ∧
      ((12 : ℕ) : ℝ) ≤ (97 : ℝ) / 16 * Real.log (97 : ℝ) ∧
      TransferBeatsScratchSampleBounds 97 2 12 (1 / 10 : ℝ) π_in π_out erm_tr := by
  let π_in : Equiv.Perm (ZMod 97) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  let erm_tr : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2) :=
    fun d =>
      if h : ∃ f ∈ transferHypothesisClass 97 2 π_in, ∀ i : Fin 12, f (d i).1 = (d i).2 then
        Classical.choose h
      else relabelFoldedTarget π_in 1
  have herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass 97 2 π_in := by
    intro d; dsimp only [erm_tr]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact ⟨1, rfl⟩
  have herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2 := by
    intro d hd
    have hex : ∃ f ∈ transferHypothesisClass 97 2 π_in, ∀ i : Fin 12, f (d i).1 = (d i).2 :=
      ⟨relabelFoldedTarget π_in π_out, ⟨π_out, rfl⟩, fun i => (hd i).symm⟩
    intro i
    simp only [erm_tr, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2 i
  have he2718 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog20 : Real.log ((2 : ℝ) / (1 / 10 : ℝ)) < (3 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.718) (k := 3) (by norm_num) (by norm_num) he2718 (by omega)
      (by norm_num)
  have hn_tr : (2 : ℝ) * (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 10 : ℝ)) ≤ ((12 : ℕ) : ℝ) := by
    norm_num at hlog20 ⊢
    linarith
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp4 : Real.exp 4 < (97 : ℝ) := by
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ he3 (Real.exp_nonneg 1) (by norm_num)
      _ < 97 := by norm_num
  have hlog97 : (4 : ℝ) < Real.log (97 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 4) hexp4
    rwa [Real.log_exp] at h
  have hn_sc : ((12 : ℕ) : ℝ) ≤ (97 : ℝ) / 16 * Real.log (97 : ℝ) := by
    norm_num
    linarith
  have hsep0 := transfer_beats_scratch_sample_separation prime_97 prime_2 (by omega) (by omega)
    π_in π_out (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
    (fun _ => relabelFoldedTarget 1 1)
  have hwor_lb : ∀ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2),
      ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod 97),
          foldedWithoutReplacementLaw 97 2 π_in' π_out 12
            {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out} := fun A_scratch =>
    (transfer_beats_scratch_sample_separation prime_97 prime_2 (by omega) (by omega)
      π_in π_out (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
      A_scratch).2.2.1
  have hiid_lb : ∀ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2),
      ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod 97),
          foldedIidDatasetLaw 97 2 π_in' π_out 12
            {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out} := fun A_scratch =>
    (transfer_beats_scratch_sample_separation prime_97 prime_2 (by omega) (by omega)
      π_in π_out (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
      A_scratch).2.2.2
  exact ⟨π_in, π_out, erm_tr, prime_97, prime_2, by omega, by omega, hn_tr, hn_sc,
    ⟨hsep0.1, hsep0.2.1, hwor_lb, hiid_lb⟩⟩


/-! ## Section 7: Consolidated Drop-One Assumption-Minimality Countermodels (18 Non-Redundant)

Every drop-one countermodel below certifies necessity of a single assumption across Task 1,
Task 2, neural architectures, optimization dynamics, symmetric label noise, adversarial
robustness, non-IID sampling, scaling phase transitions, and transfer learning.
*(Legacy `cm_folded_aperiodic_drop_not_dvd` is omitted here because
`countermodel_task2_drop_coprime` strictly subsumes it; see
`countermodel_task2_drop_coprime_subsumes_aperiodic` in Section 8.)* -/

/-- **Drop-one countermodel for `q < p` in Task 2:** taking primes `p = 3, q = 5` (dropping
`q < p` while keeping both moduli prime) makes `foldMod 3 5` injective and refutes
non-left-cancellation of `foldedTarget 3 5`. -/
theorem countermodel_task2_drop_q_lt_p :
    Nat.Prime 3 ∧
    Nat.Prime 5 ∧
    ¬ (5 < 3) ∧
    Function.Injective (foldMod 3 5) ∧
    ¬ (∃ a b₁ b₂ : ZMod 3,
        b₁ ≠ b₂ ∧ foldedTarget 3 5 (a, b₁) = foldedTarget 3 5 (a, b₂)) := by
  have hp3 : Nat.Prime 3 := by decide
  have hq5 : Nat.Prime 5 := by decide
  have hinj : Function.Injective (foldMod 3 5) := foldMod_injective_of_le 3 5 (by omega)
  have hcancel : ¬ (∃ a b₁ b₂ : ZMod 3,
      b₁ ≠ b₂ ∧ foldedTarget 3 5 (a, b₁) = foldedTarget 3 5 (a, b₂)) := by
    rintro ⟨a, b₁, b₂, hne, heq⟩
    exact hne (add_left_cancel (hinj heq))
  exact ⟨hp3, hq5, by omega, hinj, hcancel⟩

/-- **Drop-one countermodel for primality / `¬ (q ∣ p)` in Task 2:** taking `p = 6, q = 3`
(where `3 < 6` still holds, but `3 ∣ 6`) makes `foldMod 6 3` an additive group homomorphism,
makes `foldedTarget 6 3` satisfy `Task.IsAddHom`, and destroys `foldMod_aperiodic` via the
explicit nonzero period `d = 3 ≠ 0` in `ZMod 6`. -/
theorem countermodel_task2_drop_coprime :
    3 < 6 ∧
    3 ∣ 6 ∧
    (∀ a b : ZMod 6, foldMod 6 3 (a + b) = foldMod 6 3 a + foldMod 6 3 b) ∧
    Task.IsAddHom (foldedTarget 6 3) ∧
    ((3 : ZMod 6) ≠ 0 ∧ ∀ s : ZMod 6, foldMod 6 3 (s + 3) = foldMod 6 3 s) ∧
    ¬ (∀ d : ZMod 6, (∀ s : ZMod 6, foldMod 6 3 (s + d) = foldMod 6 3 s) ↔ d = 0) := by
  have hdvd : 3 ∣ 6 := ⟨2, by norm_num⟩
  have hadd : ∀ a b : ZMod 6, foldMod 6 3 (a + b) = foldMod 6 3 a + foldMod 6 3 b := by
    intro a b
    unfold foldMod
    apply ZMod.val_injective 3
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd,
      ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_add_mod]
  have hhom : Task.IsAddHom (foldedTarget 6 3) := by
    refine ⟨{ toFun := foldedTarget 6 3
              map_zero' := by
                change foldMod 6 3 (0 + 0) = 0
                simp [foldMod]
              map_add' := fun x y => by
                change foldMod 6 3 ((x.1 + y.1) + (x.2 + y.2)) =
                  foldMod 6 3 (x.1 + x.2) + foldMod 6 3 (y.1 + y.2)
                have hre : (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2) := by ring
                rw [hre, hadd] }, rfl⟩
  have h3ne0 : (3 : ZMod 6) ≠ 0 := by decide
  have hper3 : ∀ s : ZMod 6, foldMod 6 3 (s + 3) = foldMod 6 3 s := by
    intro s
    rw [hadd s 3]
    have hfold3 : foldMod 6 3 3 = 0 := by decide
    rw [hfold3, add_zero]
  have hnot_aper : ¬ (∀ d : ZMod 6,
      (∀ s : ZMod 6, foldMod 6 3 (s + d) = foldMod 6 3 s) ↔ d = 0) := by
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
    ∃ S : BatchSampling Bool Bool 3,
      Fintype.card Bool < 3 ∧
      Sampling.WithoutReplacement (Kernel.deterministic id measurable_id) S ∧
      S = 0 ∧
      S Set.univ = 0 ∧
      ¬ IsProbabilityMeasure S := by
  let κ : Kernel Bool Bool := Kernel.deterministic id measurable_id
  let S : BatchSampling Bool Bool 3 :=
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
      (S₁ S₂ : BatchSampling (ZMod 7 × ZMod 7) (ZMod 7) n),
      Sampling.GuardedContaminated (iidExampleLaw 7 1) Q₁ (ENNReal.ofReal (6 / (7 : ℝ))) S₁ ∧
      Sampling.GuardedContaminated (iidExampleLaw 7 (Equiv.swap (1 : ZMod 7) 2)) Q₂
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

/-- **Drop `q < p` from `folded_not_isAddHom`**: for primes `p = 3, q = 3` (`¬ (3 < 3)`),
`foldMod 3 3 = id` and `foldedTarget 3 3` is exact addition on `ZMod 3`, which IS an `AddHom`. -/
theorem cm_folded_not_isAddHom_drop_q_lt_p :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      Nat.Prime p ∧ Nat.Prime q ∧ ¬ (q < p) ∧
      Task.IsAddHom (foldedTarget p q) := by
  refine ⟨3, 3, inferInstance, inferInstance, by decide, by decide, by omega, ?_⟩
  refine ⟨{
    toFun := fun x => x.1 + x.2
    map_zero' := by simp
    map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel
  }, ?_⟩
  funext x
  have hfold : ∀ s : ZMod 3, foldMod 3 3 s = s := by
    intro s
    unfold foldMod
    exact ZMod.natCast_zmod_val s
  unfold foldedTarget addTarget
  exact (hfold (x.1 + x.2)).symm

/-- **Drop `3 ≤ p` from `relabel_not_identifiable_perm`**: at `p = 2`, the only two
permutations on `ZMod 2` (`1` and `Equiv.swap 0 1`) induce distinct `relabelTarget` functions
(`relabelTarget 1 (0, 0) = 0 ≠ 1 = relabelTarget (swap 0 1) (0, 0)`). -/
theorem cm_relabel_not_identifiable_perm_drop_ge3 :
    ∃ (p : ℕ) (_ : NeZero p),
      ¬ (3 ≤ p) ∧
      ¬ (∃ π₁ π₂ : Equiv.Perm (ZMod p), π₁ ≠ π₂ ∧
        relabelTarget π₁ = relabelTarget π₂) := by
  refine ⟨2, inferInstance, by omega, ?_⟩
  rintro ⟨π₁, π₂, hne, heq⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcase : ∀ π : Equiv.Perm (ZMod 2), π = 1 ∨ π = Equiv.swap (0 : ZMod 2) 1 := by
    intro π
    by_cases h0 : π 0 = 0
    · left
      ext x
      fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
        change π 1 = 1
        rcases hz2 (π 1) with h | h
        · exact absurd h h1
        · exact h
    · right
      have h0' : π 0 = 1 := by
        rcases hz2 (π 0) with h | h
        · exact absurd h h0
        · exact h
      ext x
      fin_cases x
      · change π 0 = (Equiv.swap (0 : ZMod 2) 1) 0
        rw [h0', Equiv.swap_apply_left]
      · have h1 : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
        have h1' : π 1 = 0 := by
          rcases hz2 (π 1) with h | h
          · exact h
          · exact absurd h h1
        change π 1 = (Equiv.swap (0 : ZMod 2) 1) 1
        rw [h1', Equiv.swap_apply_right]
  have hval := congrFun heq (0, 0)
  have h1_00 : relabelTarget (1 : Equiv.Perm (ZMod 2)) (0, 0) = 0 := by
    unfold relabelTarget
    decide
  have hsw_00 : relabelTarget (Equiv.swap (0 : ZMod 2) 1) (0, 0) = 1 := by
    unfold relabelTarget
    simp only [Equiv.symm_swap, Equiv.swap_apply_left]
    decide
  rcases hcase π₁ with rfl | rfl <;> rcases hcase π₂ with rfl | rfl
  · exact hne rfl
  · rw [h1_00, hsw_00] at hval; exact absurd hval (by decide)
  · rw [hsw_00, h1_00] at hval; exact absurd hval (by decide)
  · exact hne rfl

/-- **Drop `4 ≤ p` from `circularConvNet_cannot_solve_arbitrary_relabel`**: at `p = 2`
(`¬ 4 ≤ 2`), BOTH permutations on `ZMod 2` (`1` and `Equiv.swap 0 1`) are solved with strict
argmax margin by an explicit `CircularConvNet 2`. -/
theorem cm_circularConv_relabel_drop_ge4 :
    ∃ (p : ℕ) (_ : NeZero p),
      ¬ (4 ≤ p) ∧
      ¬ (∃ π : Equiv.Perm (ZMod p),
        ∀ θ : CircularConvNet p,
          ¬ (∀ a b c : ZMod p,
            c ≠ relabelTarget π (a, b) →
            circConvNetLogits θ (a, b) c <
              circConvNetLogits θ (a, b) (relabelTarget π (a, b)))) := by
  refine ⟨2, inferInstance, by omega, ?_⟩
  rintro ⟨π, hno⟩
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h0 : π 0 = 0
  · have hπ : π = 1 := by
      ext x; fin_cases x
      · exact h0
      · have h1 : π 1 ≠ 0 := fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
        change π 1 = 1
        rcases hz2 (π 1) with h | h
        · exact absurd h h1
        · exact h
    subst hπ
    apply hno (canonicalConvNet 2)
    intro a b c hc
    rw [circularConvNet_exact_task1, circularConvNet_exact_task1]
    have hrel : relabelTarget (1 : Equiv.Perm (ZMod 2)) (a, b) = addTarget 2 (a, b) := rfl
    rw [hrel] at hc ⊢
    simp [hc]
  · have hπ : π = Equiv.swap (0 : ZMod 2) 1 := by
      have h0' : π 0 = 1 := by
        rcases hz2 (π 0) with h | h
        · exact absurd h h0
        · exact h
      ext x; fin_cases x
      · change π 0 = (Equiv.swap (0 : ZMod 2) 1) 0
        rw [h0', Equiv.swap_apply_left]
      · have h1 : π 1 ≠ 1 := fun h => absurd (π.injective (h.trans h0'.symm)) (by decide)
        have h1' : π 1 = 0 := by
          rcases hz2 (π 1) with h | h
          · exact h
          · exact absurd h h1
        change π 1 = (Equiv.swap (0 : ZMod 2) 1) 1
        rw [h1', Equiv.swap_apply_right]
    subst hπ
    let θ_sw : CircularConvNet 2 := { filter := oneHot (1 : ZMod 2) }
    have hsw_eq : ∀ a b : ZMod 2,
        relabelTarget (Equiv.swap (0 : ZMod 2) 1) (a, b) = a + b + 1 := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [relabelTarget] <;> decide
    apply hno θ_sw
    intro a b c hc
    rw [hsw_eq] at hc ⊢
    rw [circConvNetLogits_eq, circConvNetLogits_eq]
    have hsub1 : (a + b + 1) - (a + b) = (1 : ZMod 2) := by ring
    have hsubc : c - (a + b) ≠ (1 : ZMod 2) := by
      intro heq
      apply hc
      calc c = (c - (a + b)) + (a + b) := by ring
        _ = 1 + (a + b) := by rw [heq]
        _ = a + b + 1 := by ring
    simp [θ_sw, oneHot, hsub1, hsubc]

/-- **Drop `η < 2 / μ` (Learning-Rate Stability Threshold):**
at `p = 5`, `α = 1`, `wd = 1` (`μ = 2`), setting `η = 3 / μ = 3 / 2` violates `η < 2 / μ` and
forces exact unbounded exponential divergence `|e(t)| → +∞` (refuting convergence to `0`). -/
theorem countermodel_drop_lr_stability_bound :
    ∃ (π : Equiv.Perm (ZMod 5)) (j₀ : Fin (2 * 5)) (η : ℝ),
      η = 3 / (1 + 1 : ℝ) ∧
      ¬ (η < 2 / (1 + 1 : ℝ)) ∧
      1 < |1 - η * (1 + 1)| ∧
      Filter.Tendsto
        (fun t : ℕ =>
          |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) η 1 (fun _ _ => 0) t 0) j₀ -
            ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀|)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto
        (fun t : ℕ =>
          |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) η 1 (fun _ _ => 0) t 0) j₀ -
            ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀|)
        Filter.atTop (nhds 0) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let j₀ : Fin (2 * 5) := pairIdxEquiv 5 (0, 0)
  let η : ℝ := 3 / (1 + 1 : ℝ)
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hdiag := lr_phase_diagram hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π) zero_le_one (fun _ _ => 0)
  have hP0 : fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ = 0 := by
    unfold fourierSymProj; dsimp only; split_ifs <;> ring
  have hne : fourierSymProj (fun _ : Fin (2 * 5) => (0 : ℝ)) j₀ ≠
      ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀ := by
    rw [hP0]
    unfold fourierTask1Readout
    simp only [j₀, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte, fourierAngle_zero_fin,
      Real.cos_zero, mul_one]
    norm_num
  have hdiv := hdiag.2.2 η (by norm_num [η])
  have htend_top := hdiv.2 0 j₀ hne
  have hnot_zero : ¬ Filter.Tendsto
      (fun t : ℕ =>
        |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) η 1 (fun _ _ => 0) t 0) j₀ -
          ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀|)
      Filter.atTop (nhds 0) := by
    intro h0
    have hge1 := Filter.tendsto_atTop.mp htend_top 1
    have hlt1 : ∀ᶠ t : ℕ in Filter.atTop,
        |fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) η 1 (fun _ _ => 0) t 0) j₀ -
          ((1 : ℝ) / (1 + 1)) * fourierTask1Readout π 0 j₀| < 1 :=
      h0.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.mono fun t ht => by
        rw [Real.dist_eq, sub_zero] at ht
        exact lt_of_le_of_lt (le_abs_self _) ht
    obtain ⟨t, h1, h2⟩ := (hge1.and hlt1).exists
    linarith
  exact ⟨π, j₀, η, rfl, by norm_num [η], hdiv.1, htend_top, hnot_zero⟩

/-- **Drop `wd > 0` (`wd = 0`, Weight-Decay Regularization):**
setting `wd = 0` at `p = 5` leaves the nonzero null-space coordinate `j₀ = pairIdxEquiv 5 (0, 1)`
permanently frozen at `1 ≠ 0` under BOTH gradient descent (`spectralGDTrajectory ... 0`) and
unregularized Adam (`vecAdamTrajectory`), refuting null-space decay to `0`. -/
theorem countermodel_drop_weight_decay_positive :
    ∃ (π : Equiv.Perm (ZMod 5)) (W₀ : ZMod 5 → Fin (2 * 5) → ℝ)
      (j₀ : Fin (2 * 5)) (ast₀ : VecAdamState (Fin (2 * 5))),
      ¬ ((0 : ℝ) < 0) ∧
      (∀ t : ℕ,
        spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0 j₀ -
          fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0) j₀ = 1) ∧
      ¬ Filter.Tendsto
        (fun t : ℕ =>
          |spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0 j₀ -
            fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
              (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0) j₀|)
        Filter.atTop (nhds 0) ∧
      (∀ t : ℕ,
        (vecAdamTrajectory (1 / 2) (9 / 10) (999 / 1000) (1 / 1000)
          (fun _ _ _ => 0) ast₀ t).params j₀ = 1) := by
  let π : Equiv.Perm (ZMod 5) := 1
  let W₀ : ZMod 5 → Fin (2 * 5) → ℝ := fun _ _ => 1
  let j₀ : Fin (2 * 5) := pairIdxEquiv 5 (0, 1)
  let ast₀ : VecAdamState (Fin (2 * 5)) :=
    { params := fun _ => 1, m1 := fun _ => 0, v2 := fun _ => 0, step := 0 }
  have hG := fourierFeatureMap_isSpectralProjGram π
  have hwd3 := wd_three_regime_phase_diagram hG (fourierTask1Readout_proj π)
    (fourierTask1Readout_realizes π)
  have hinit1 : W₀ 0 j₀ - fourierSymProj (W₀ 0) j₀ = 1 := by
    unfold fourierSymProj
    simp only [W₀, j₀, Equiv.symm_apply_apply, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    ring
  have hgd_persist : ∀ t : ℕ,
      spectralGDTrajectory (fourierFeatureMap π)
          (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0 j₀ -
        fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
          (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0) j₀ = 1 := by
    intro t
    rw [hwd3.1 (1 / 2) W₀ t 0 j₀, hinit1]
  have hnot_zero : ¬ Filter.Tendsto
      (fun t : ℕ =>
        |spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0 j₀ -
          fourierSymProj (spectralGDTrajectory (fourierFeatureMap π)
            (fun x c => if c = relabelTarget π x then 1 else 0) (1 / 2) 0 W₀ t 0) j₀|)
      Filter.atTop (nhds 0) := by
    simp_rw [hgd_persist, abs_one]
    intro h0
    have hne : (1 : ℝ) ≠ 0 := one_ne_zero
    exact hne (tendsto_nhds_unique tendsto_const_nhds h0)
  have hadam_persist : ∀ t : ℕ,
      (vecAdamTrajectory (1 / 2) (9 / 10) (999 / 1000) (1 / 1000)
        (fun _ _ _ => 0) ast₀ t).params j₀ = 1 := fun t => by
    rw [hwd3.2.1 (1 / 2) (9 / 10) (999 / 1000) (1 / 1000) (fun _ _ _ => 0) ast₀ j₀
      (fun _ _ => rfl) rfl rfl t]
  exact ⟨π, W₀, j₀, ast₀, lt_irrefl 0, hgd_persist, hnot_zero, hadam_persist⟩

/-- **Drop `η_noise < 1` (`η_noise = 1`, Pure Uniform Label Noise):**
at `p = 5` and `η = 1` (violating `η < 1`), every hypothesis `h` has zero excess risk
(`risk h - bestRisk = 0`) and two distinct Task-1 targets induce identical data laws
(`tvDist = 0`). -/
theorem countermodel_drop_symLabelNoise_lt_one :
    ∃ (κ₁ κ₂ : Kernel (ZMod 5 × ZMod 5) (ZMod 5)),
      ¬ ((1 : ℝ≥0∞) < 1) ∧
      Task.GuardedSymmetricLabelNoise κ₁ (relabelTarget (p := 5) 1) 1 ∧
      Task.GuardedSymmetricLabelNoise κ₂ (relabelTarget (p := 5) (Equiv.swap 1 2)) 1 ∧
      relabelTarget (p := 5) (Equiv.swap 1 2) ≠ relabelTarget (p := 5) 1 ∧
      (∀ h : ZMod 5 × ZMod 5 → ZMod 5,
        StatLean.StatisticalLearning.risk
            ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁)
            Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss h -
          StatLean.StatisticalLearning.bestRisk
            ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁)
            {g : ZMod 5 × ZMod 5 → ZMod 5 | Measurable g}
            Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss = 0) ∧
      Probability.tvDist
        ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁)
        ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₂) = 0 := by
  let κ₁ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel (relabelTarget (p := 5) 1) 1
  let κ₂ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel
    (relabelTarget (p := 5) (Equiv.swap 1 2)) 1
  have hG₁ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelTarget (p := 5) 1) le_rfl
  have hG₂ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded
    (relabelTarget (p := 5) (Equiv.swap 1 2)) le_rfl
  have hne : relabelTarget (p := 5) (Equiv.swap 1 2) ≠ relabelTarget (p := 5) 1 :=
    swap_one_two_ne_target_one (p := 5) (by omega)
  have hex0 : ∀ h : ZMod 5 × ZMod 5 → ZMod 5,
      StatLean.StatisticalLearning.risk
          ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁)
          Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss h -
        StatLean.StatisticalLearning.bestRisk
          ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁)
          {g : ZMod 5 × ZMod 5 → ZMod 5 | Measurable g}
          Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss = 0 := by
    intro h
    rw [(task1_symLabelNoise_exact_excessRisk (p := 5) 1 hG₁ h).2.2]
    simp
  have htv0 : Probability.tvDist
      ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₁)
      ((uniformOn (Set.univ : Set (ZMod 5 × ZMod 5))) ⊗ₘ κ₂) = 0 := by
    rw [Theorems.Limits.SymmetricLabelNoise.symLabelNoise_tvDist_eq hG₁ hG₂]
    simp
  exact ⟨κ₁, κ₂, lt_irrefl 1, hG₁, hG₂, hne, hex0, htv0⟩

/-- **Drop `r ≤ r_cert` (Certified Adversarial Robustness Radius):**
at `(p = 5, q = 2)`, stepping outside the certified radii to `r = √2` enables an explicit
constructive `ℓ₂`-norm-`√2` perturbation achieving 100% misclassification (`strictZeroOneLoss = 1`)
on EVERY input `(a, b) ∈ ZMod 5 × ZMod 5` for BOTH Task 1 and Task 2. -/
theorem countermodel_drop_certified_robust_radius :
    ∃ (π_in : Equiv.Perm (ZMod 5)) (π_out : Equiv.Perm (ZMod 2)),
      ¬ (Real.sqrt 2 ≤ 1 / (50 * Real.sqrt (5 : ℝ))) ∧
      ¬ (Real.sqrt 2 ≤ 1 / (50 * ((5 / 2 + 1 : ℕ) : ℝ) * Real.sqrt (5 : ℝ))) ∧
      (∀ a b : ZMod 5, ∃ δ_a δ_b : ZMod 5 → ℝ,
        l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
        strictZeroOneLoss
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
          (relabelTarget π_in (a, b)) = 1) ∧
      (∀ a b : ZMod 5, ∃ δ_a δ_b : ZMod 5 → ℝ,
        l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
        strictZeroOneLoss
          (foldModHead 5 2 π_in π_out
            (quadLogitsVec (fourierQuadMLP π_in)
              (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
          (relabelFoldTarget 5 2 π_in π_out (a, b)) = 1) := by
  let π_in : Equiv.Perm (ZMod 5) := 1
  let π_out : Equiv.Perm (ZMod 2) := 1
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5 : (1 : ℝ) ≤ Real.sqrt (5 : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnot1 : ¬ (Real.sqrt 2 ≤ 1 / (50 * Real.sqrt (5 : ℝ))) := by
    have hle : 1 / (50 * Real.sqrt (5 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hnot2 : ¬ (Real.sqrt 2 ≤ 1 / (50 * ((5 / 2 + 1 : ℕ) : ℝ) * Real.sqrt (5 : ℝ))) := by
    have hle : 1 / (50 * ((5 / 2 + 1 : ℕ) : ℝ) * Real.sqrt (5 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      norm_num
      linarith
    linarith
  have hatk1 : ∀ a b : ZMod 5, ∃ δ_a δ_b : ZMod 5 → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      strictZeroOneLoss
        (quadLogitsVec (fourierQuadMLP π_in)
          (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i))
        (relabelTarget π_in (a, b)) = 1 :=
    fun a b => (fourier_circuit_robustness_bracket_task1 (p := 5) (by omega) π_in a b).2
  have hatk2 : ∀ a b : ZMod 5, ∃ δ_a δ_b : ZMod 5 → ℝ,
      l2NormVec δ_a = Real.sqrt 2 ∧ l2NormVec δ_b = 0 ∧
      strictZeroOneLoss
        (foldModHead 5 2 π_in π_out
          (quadLogitsVec (fourierQuadMLP π_in)
            (fun i => oneHot a i + δ_a i) (fun i => oneHot b i + δ_b i)))
        (relabelFoldTarget 5 2 π_in π_out (a, b)) = 1 :=
    fun a b => (fourier_circuit_robustness_bracket_task2 (p := 5) (q := 2) (by omega) (by omega)
      π_in π_out a b).2
  exact ⟨π_in, π_out, hnot1, hnot2, hatk1, hatk2⟩

/-- **Drop `ε < 4 * q / p²` (Task-2 Sharp Contamination Threshold):**
at `(p = 293, q = 2)` and `ε = 4 * 2 / 293²` (strictly inside Task 1's recoverable regime
`ε < 1 / (36 * 293)`!), dropping `ε < 4 * q / p²` breaks Task 2 completely (`tvDist S₁ S₂ = 0`,
minimax expected 0-1 risk `≥ 2 / 293²`) at every sample size `n`, including `n = 127000` where
Task 1 succeeds w.p. `≥ 1 / 2`. -/
theorem countermodel_drop_task2_contamination_lt_4q_div_psq :
    ∃ (ε : ℝ≥0∞) (Q₁ : Measure ((ZMod 293 × ZMod 293) × ZMod 2))
      (S₁ S₂ : BatchSampling (ZMod 293 × ZMod 293) (ZMod 2) 127000),
      ¬ (ε < ENNReal.ofReal (4 * (2 : ℝ) / ((293 : ℝ) * (293 : ℝ)))) ∧
      ε < ENNReal.ofReal (1 / (36 * (293 : ℝ))) ∧
      (∀ (Q : Measure ((ZMod 293 × ZMod 293) × ZMod 293))
        (S : BatchSampling (ZMod 293 × ZMod 293) (ZMod 293) 127000),
        Sampling.GuardedContaminated (iidExampleLaw 293 1) Q ε S →
        S {d | ∃ f ∈ relabelHypothesisClass 293, f ≠ relabelTarget (p := 293) 1 ∧
          empErrRate d f ≤ empErrRate d (relabelTarget (p := 293) 1)} ≤
            ENNReal.ofReal (1 / 2 : ℝ)) ∧
      Sampling.GuardedContaminated (foldedIidExampleLaw 293 2 1 1) Q₁ ε S₁ ∧
      Probability.tvDist S₁ S₂ = 0 ∧
      (∀ A : (Fin 127000 → (ZMod 293 × ZMod 293) × ZMod 2) → (ZMod 293 × ZMod 293 → ZMod 2),
        ENNReal.ofReal ((2 : ℝ) / ((293 : ℝ) * (293 : ℝ))) ≤
          max (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget (p := 293) (qMod := 2) 1 1)) ∂S₁)
              (∫⁻ d, ENNReal.ofReal (foldedDisagreeFrac (A d)
                (relabelFoldedTarget (p := 293) (qMod := 2)
                  (Equiv.swap (0 : ZMod 293) (2 : ZMod 293) * 1) 1)) ∂S₂)) := by
  let ε : ℝ≥0∞ := ENNReal.ofReal (4 * (2 : ℝ) / ((293 : ℝ) * (293 : ℝ)))
  have hε_lt_t1 : ε < ENNReal.ofReal (1 / (36 * (293 : ℝ))) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hε_hi : ε ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  have he27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog9 : Real.log (6 * (293 : ℝ) / (1 / 2 : ℝ)) < (9 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.7) (k := 9) (by norm_num) (by norm_num) he27 (by omega)
      (by norm_num)
  have hsample : 48 * (293 : ℝ) * Real.log (6 * (293 : ℝ) / (1 / 2 : ℝ)) ≤ ((127000 : ℕ) : ℝ) := by
    norm_num at hlog9 ⊢
    linarith
  have ht1 : ∀ (Q : Measure ((ZMod 293 × ZMod 293) × ZMod 293))
      (S : BatchSampling (ZMod 293 × ZMod 293) (ZMod 293) 127000),
      Sampling.GuardedContaminated (iidExampleLaw 293 1) Q ε S →
      S {d | ∃ f ∈ relabelHypothesisClass 293, f ≠ relabelTarget (p := 293) 1 ∧
        empErrRate d f ≤ empErrRate d (relabelTarget (p := 293) 1)} ≤
          ENNReal.ofReal (1 / 2 : ℝ) := fun Q S hG =>
    contaminated_minEmpErr_recovery_bound (p := 293) (by omega) 1 hG hε_lt_t1.le
      (by norm_num) (by norm_num) hsample
  obtain ⟨Q₁, _, S₁, S₂, hG₁, _, htv, _, hrisk⟩ :=
    folded_contaminated_sharp_breakdown_leCam_lower_bound prime_293 prime_2 (by omega)
      (by omega) 1 1 127000 le_rfl hε_hi
  exact ⟨ε, Q₁, S₁, S₂, lt_irrefl ε, hε_lt_t1, ht1, hG₁, htv, hrisk⟩

/-- **Drop `Sampling.IID` (Non-IID Block-Correlated Sampling):**
at `p = 5, n = 4, τ = 2`, `blockCorrelatedLaw (iidExampleLaw 5 1) 4 2` strictly violates
`Sampling.IID` while satisfying `BlockIndependent` and retaining the non-IID PAC bound. -/
theorem countermodel_drop_iid_blockCorrelated :
    ∃ S : BatchSampling (ZMod 5 × ZMod 5) (ZMod 5) 4,
      BlockIndependent (iidExampleLaw 5 1) 2 (by omega) S ∧
      ¬ Sampling.IID (iidExampleLaw 5 1) S ∧
      S {d | ∃ f ∈ relabelHypothesisClass 5, (∀ i : Fin 4, f (d i).1 = (d i).2) ∧
          (1 / 2 : ℝ) < disagreeFrac f (relabelTarget (p := 5) 1)} ≤
        ENNReal.ofReal
          ((((Nat.factorial 5 / Nat.totient 5 : ℕ) : ℝ)) *
            Real.exp (-((4 / 2 : ℕ) : ℝ) * (1 / 2 : ℝ))) := by
  let S := blockCorrelatedLaw (iidExampleLaw 5 1) 4 2 (by omega)
  have hblk := blockCorrelatedLaw_blockIndependent (iidExampleLaw 5 1) 4 2 (by omega)
  let A : Set ((ZMod 5 × ZMod 5) × ZMod 5) := {((0, 0), relabelTarget (p := 5) 1 (0, 0))}
  have hA_eq : iidExampleLaw 5 1 A = (1 : ℝ≥0∞) / 25 := by
    rw [iidExampleLaw_eq_map, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun x : ZMod 5 × ZMod 5 => (x, relabelTarget (p := 5) 1 x)) ⁻¹' A =
        {((0 : ZMod 5), 0)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, A]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
    rw [hpre, uniformOn_univ, Measure.count_singleton' (measurableSet_singleton _),
      Fintype.card_prod, ZMod.card]
    norm_num
  have hnot_iid : ¬ Sampling.IID (iidExampleLaw 5 1) S :=
    blockCorrelatedLaw_not_iid (ρ := iidExampleLaw 5 1) (n := 4) (τ := 2)
      (by omega) (by omega) (A := A) (measurableSet_singleton _)
      (by rw [hA_eq]; exact ENNReal.div_pos one_ne_zero (by norm_num))
      (by rw [hA_eq]; exact ENNReal.div_lt_of_lt_mul (by norm_num))
  have hpac := task1_blockMixing_pac_bound (p := 5) (n := 4) (τ := 2) (by omega) 1 hblk (1 / 2)
  exact ⟨S, hblk, hnot_iid, hpac⟩

/-- **Drop Supercritical `n / (p log p)` Scaling:**
dropping the supercritical sample-growth condition in favor of subcritical `n_sub p = 1` violates
the supercritical threshold and forces `task1WoRMinimaxErr` to remain eventually `≥ 1 / 4`,
strictly refuting `Filter.Tendsto ... (nhds 0)`. -/
theorem countermodel_drop_supercritical_scaling :
    ∃ (n_sub : ℕ → ℕ) (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1))),
      ¬ (∀ᶠ p : ℕ in Filter.atTop,
          8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n_sub p : ℝ)) ∧
      (∀ᶠ p : ℕ in (task1FamilySetup n_sub πs).indexFilter,
        ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n_sub p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sub p))
          (task1FamilySetup n_sub πs).indexFilter (nhds 0) := by
  let n_sub : ℕ → ℕ := fun _ => 1
  let πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1)) := fun _ => 1
  have hnot_sup : ¬ (∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n_sub p : ℝ)) := by
    intro hsup
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsup
    let p := max N 2
    have hpN : N ≤ p := le_max_left _ _
    have hp2 : 2 ≤ p := le_max_right _ _
    have hle := hN p hpN
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have he3 : Real.exp 1 < 4 * (p : ℝ) * (p : ℝ) :=
      lt_trans Real.exp_one_lt_d9 (by nlinarith)
    have hlog1 : (1 : ℝ) < Real.log (4 * (p : ℝ) * (p : ℝ)) := by
      have h := Real.log_lt_log (Real.exp_pos 1) he3
      rwa [Real.log_exp] at h
    dsimp only [n_sub] at hle
    norm_num at hle
    nlinarith
  have hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n_sub p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨17, fun p hp => ?_⟩
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 < (16 : ℝ) := by
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 2 := pow_lt_pow_left₀ he3 (Real.exp_nonneg 1) (by norm_num)
        _ < 16 := by norm_num
    have hlog16 : (2 : ℝ) < Real.log (16 : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos 2) hexp2
      rwa [Real.log_exp] at h
    have h16le : (16 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ p - 1 by omega)
    have hlogp : (2 : ℝ) < Real.log ((p - 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hlog16 (Real.log_le_log (by norm_num) h16le)
    have hp17 : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    dsimp only [n_sub]; push_cast; nlinarith
  have hlb := task1_scaling_law_subcritical_lower_bound n_sub hsub
  exact ⟨n_sub, πs, hnot_sup, hlb.1, hlb.2⟩

/-- **Drop Task-1 Pretrained Backbone (`Objects.AdaptSetup`):**
at `(p = 97, q = 2)` and `n = 12`, Transfer with the frozen Task-1 backbone achieves failure
probability `≤ 1 / 10` (both WoR and IID) and zero adapted risk, whereas dropping the pretrained
backbone forces EVERY from-scratch Task-2 learner to suffer worst-case error `≥ 1 / 4 > 1 / 10`
(so no from-scratch algorithm can achieve the `1 / 10` error guarantee). -/
theorem countermodel_drop_pretrained_backbone_task2 :
    ∃ (erm_tr : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2)),
      foldedWithoutReplacementLaw 97 2 1 1 12
          {d | erm_tr d ≠ relabelFoldedTarget (p := 97) (qMod := 2) 1 1} ≤
        ENNReal.ofReal (1 / 10 : ℝ) ∧
      foldedIidDatasetLaw 97 2 1 1 12
          {d | erm_tr d ≠ relabelFoldedTarget (p := 97) (qMod := 2) 1 1} ≤
        ENNReal.ofReal (1 / 10 : ℝ) ∧
      adaptEnnRisk (transferAdaptSetup 97 2 1 1 12)
          (Architectures.foldModMatrix 97 2 1 1) = 0 ∧
      ¬ (∃ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2),
          (⨆ π_in' : Equiv.Perm (ZMod 97),
            foldedWithoutReplacementLaw 97 2 π_in' 1 12
              {d | A_scratch d ≠ relabelFoldedTarget π_in' 1}) ≤ ENNReal.ofReal (1 / 10 : ℝ)) ∧
      ¬ (∃ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2),
          (⨆ π_in' : Equiv.Perm (ZMod 97),
            foldedIidDatasetLaw 97 2 π_in' 1 12
              {d | A_scratch d ≠ relabelFoldedTarget π_in' 1}) ≤ ENNReal.ofReal (1 / 10 : ℝ)) := by
  let erm_tr : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) → (ZMod 97 × ZMod 97 → ZMod 2) :=
    fun d =>
      if h : ∃ f ∈ transferHypothesisClass 97 2 1, ∀ i : Fin 12, f (d i).1 = (d i).2 then
        Classical.choose h
      else relabelFoldedTarget 1 1
  have herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass 97 2 1 := by
    intro d; dsimp only [erm_tr]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact ⟨1, rfl⟩
  have herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget (p := 97) (qMod := 2) 1 1 (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2 := by
    intro d hd
    have hex : ∃ f ∈ transferHypothesisClass 97 2 1, ∀ i : Fin 12, f (d i).1 = (d i).2 :=
      ⟨relabelFoldedTarget 1 1, ⟨1, rfl⟩, fun i => (hd i).symm⟩
    intro i
    simp only [erm_tr, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2 i
  have he2718 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog20 : Real.log ((2 : ℝ) / (1 / 10 : ℝ)) < (3 : ℕ) :=
    log_lt_of_lt_pow_base (b := 2.718) (k := 3) (by norm_num) (by norm_num) he2718 (by omega)
      (by norm_num)
  have hn_tr : (2 : ℝ) * (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 10 : ℝ)) ≤ ((12 : ℕ) : ℝ) := by
    norm_num at hlog20 ⊢; linarith
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp4 : Real.exp 4 < (97 : ℝ) := by
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 4 := pow_lt_pow_left₀ he3 (Real.exp_nonneg 1) (by norm_num)
      _ < 97 := by norm_num
  have hlog97 : (4 : ℝ) < Real.log (97 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 4) hexp4
    rwa [Real.log_exp] at h
  have hn_sc : ((12 : ℕ) : ℝ) ≤ (97 : ℝ) / 16 * Real.log (97 : ℝ) := by
    norm_num; linarith
  have hbase := transfer_beats_scratch_task2 prime_97 prime_2 (by omega) (by omega)
    1 1 (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
    (fun _ => relabelFoldedTarget 1 1)
  have hnot_le : ¬ (ENNReal.ofReal (1 / 4 : ℝ) ≤ ENNReal.ofReal (1 / 10 : ℝ)) := by
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)]; norm_num
  have hno_wor : ¬ (∃ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) →
      (ZMod 97 × ZMod 97 → ZMod 2),
      (⨆ π_in' : Equiv.Perm (ZMod 97),
        foldedWithoutReplacementLaw 97 2 π_in' 1 12
          {d | A_scratch d ≠ relabelFoldedTarget π_in' 1}) ≤ ENNReal.ofReal (1 / 10 : ℝ)) := by
    rintro ⟨A_scratch, hle⟩
    have hlb := (transfer_beats_scratch_task2 prime_97 prime_2 (by omega) (by omega)
      1 1 (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
      A_scratch).2.2.2.2.1
    exact hnot_le (hlb.trans hle)
  have hno_iid : ¬ (∃ A_scratch : (Fin 12 → (ZMod 97 × ZMod 97) × ZMod 2) →
      (ZMod 97 × ZMod 97 → ZMod 2),
      (⨆ π_in' : Equiv.Perm (ZMod 97),
        foldedIidDatasetLaw 97 2 π_in' 1 12
          {d | A_scratch d ≠ relabelFoldedTarget π_in' 1}) ≤ ENNReal.ofReal (1 / 10 : ℝ)) := by
    rintro ⟨A_scratch, hle⟩
    have hlb := (transfer_beats_scratch_task2 prime_97 prime_2 (by omega) (by omega)
      1 1 (by norm_num) (by norm_num) (by omega) hn_tr hn_sc erm_tr herm_mem herm_fit
      A_scratch).2.2.2.2.2.1
    exact hnot_le (hlb.trans hle)
  exact ⟨erm_tr, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.2.2, hno_wor, hno_iid⟩

/-- **Drop Known-Group `π = 1` Alignment (`CircularConvNet`):**
at `p = 5`, `canonicalConvNet 5` solves known-group (`π = 1`) canonical modular addition
`addTarget 5` with only `5` parameters (`circularConvNet_exact_task1`), whereas dropping the
known-group `π = 1` assumption in favor of the explicit transposition
`π = Equiv.swap (0 : ZMod 5) 1 ≠ 1` makes exact argmax classification PROVABLY IMPOSSIBLE for
EVERY `θ : CircularConvNet 5`. -/
theorem countermodel_drop_known_group_circularConv :
    ∃ π : Equiv.Perm (ZMod 5),
      π = Equiv.swap (0 : ZMod 5) 1 ∧
      π ≠ 1 ∧
      (∀ a b c : ZMod 5,
        circConvNetLogits (canonicalConvNet 5) (a, b) c =
          if c = addTarget 5 (a, b) then (1 : ℝ) else 0) ∧
      (∀ θ : CircularConvNet 5,
        ¬ (∀ a b c : ZMod 5, c ≠ relabelTarget π (a, b) →
          circConvNetLogits θ (a, b) c <
            circConvNetLogits θ (a, b) (relabelTarget π (a, b)))) := by
  let π : Equiv.Perm (ZMod 5) := Equiv.swap (0 : ZMod 5) 1
  have hne : π ≠ 1 := by
    intro h
    have h0 : π (0 : ZMod 5) = (1 : Equiv.Perm (ZMod 5)) (0 : ZMod 5) :=
      congrFun (congrArg DFunLike.coe h) 0
    have : (1 : ZMod 5) = 0 := by simpa [π] using h0
    exact (by decide : (1 : ZMod 5) ≠ 0) this
  have _ := circularConvNet_cannot_solve_arbitrary_relabel (p := 5) (by omega)
  exact ⟨π, rfl, hne, circularConvNet_exact_task1 (p := 5),
    circularConvNet_cannot_solve_swap01 (p := 5) (by omega)⟩

/-! ## Section 8: Tier-A `Witnessed`, `Problems.TheoremFamily`, and Kernel-Checked `Dominates` -/

/-- **Tier-A `WellPosedWitnessed` certificate** for the Task-2 without-replacement `BatchSetup`
region at every prime pair `(p, q)` with `q < p`. -/
theorem foldedWoRRegion_wellPosedWitnessed (p q : ℕ) [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) :
    WellPosedWitnessed
      {s : BatchSetup (ZMod p × ZMod p) (ZMod q) (ZMod q)
          (ZMod p × ZMod p → ZMod q) (ZMod p × ZMod p → ZMod q) 1 |
        Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := p) (qMod := q) 1 1)
          s.sampling} := by
  obtain ⟨_, _, _, _, _, _, _, hwp, hwor, _, _, _⟩ :=
    witness_foldedModAdd_of_prime_lt p q hp hq hqp
  exact ⟨foldedWitnessSetup p q 1 1 1, hwor, hwp⟩

/-- Concrete Tier-A `WellPosedWitnessed` certificate for `(p, q) = (5, 2)`. -/
theorem foldedWoRRegion_5_2_wellPosedWitnessed :
    WellPosedWitnessed
      {s : BatchSetup (ZMod 5 × ZMod 5) (ZMod 2) (ZMod 2)
          (ZMod 5 × ZMod 5 → ZMod 2) (ZMod 5 × ZMod 5 → ZMod 2) 1 |
        Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 5) (qMod := 2) 1 1)
          s.sampling} :=
  foldedWoRRegion_wellPosedWitnessed 5 2 prime_5 prime_2 (by omega)

/-- Concrete Tier-A `WellPosedWitnessed` certificate for `(p, q) = (17, 3)`. -/
theorem foldedWoRRegion_17_3_wellPosedWitnessed :
    WellPosedWitnessed
      {s : BatchSetup (ZMod 17 × ZMod 17) (ZMod 3) (ZMod 3)
          (ZMod 17 × ZMod 17 → ZMod 3) (ZMod 17 × ZMod 17 → ZMod 3) 1 |
        Sampling.GuardedWithoutReplacement (relabelFoldedTask (p := 17) (qMod := 3) 1 1)
          s.sampling} :=
  foldedWoRRegion_wellPosedWitnessed 17 3 prime_17 prime_3 (by omega)

/-- **Tier-A `Witnessed` certificate** for the strictly non-IID `BlockIndependent` region at
`p = 5, n = 400, τ = 2`. -/
theorem blockIndependentRegion_5_witnessed :
    Witnessed
      {S : BatchSampling (ZMod 5 × ZMod 5) (ZMod 5) 400 |
        ∃ π : Equiv.Perm (ZMod 5),
          BlockIndependent (iidExampleLaw 5 π) 2 (by omega) S ∧
          ¬ Sampling.IID (iidExampleLaw 5 π) S} := by
  obtain ⟨π, S, hblk, hnot_iid, _, _, _⟩ := witness_blockMixing_task1_pac
  exact ⟨S, π, hblk, hnot_iid⟩

/-- Query bundle for Task-1 symmetric-label-noise identifiability on `ZMod p`. -/
structure Task1SymNoiseIdentQuery (p : ℕ) [NeZero p] where
  π : Equiv.Perm (ZMod p)
  κ : Kernel (ZMod p × ZMod p) (ZMod p)
  η : ℝ≥0∞
  h : ZMod p × ZMod p → ZMod p

/-- **Kernel-proved `Problems.TheoremFamily`** for Task-1 identifiability under any guarded
symmetric label noise strictly below pure uniform noise (`η < 1`). -/
def task1SymLabelNoiseIdentifiable_theoremFamily (p : ℕ) [NeZero p] :
    TheoremFamily (Task1SymNoiseIdentQuery p) where
  region := {q | Task.GuardedSymmetricLabelNoise q.κ (relabelTarget q.π) q.η ∧ q.η < 1}
  conclusion := fun q =>
    (StatLean.StatisticalLearning.risk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ q.κ)
        Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss q.h -
      StatLean.StatisticalLearning.bestRisk
        ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ q.κ)
        {g : ZMod p × ZMod p → ZMod p | Measurable g}
        Theorems.Limits.SymmetricLabelNoise.zeroOnePointLoss = 0) ↔
      q.h = relabelTarget q.π
  family := .identifiability
  signature :=
    { observable := .identifiability
      operator := .valueBound
      quantifier := .deterministic
      modality := .exact }
  proved := fun q hq => by
    constructor
    · intro h0
      by_contra hne
      exact ne_of_gt (task1_symLabelNoise_identifiable_of_lt_one q.π hq.1 hq.2 q.h hne) h0
    · intro heq
      rw [heq, (task1_symLabelNoise_exact_excessRisk q.π hq.1 (relabelTarget q.π)).2.2]
      simp [disagreeFrac, disagreeCount, disagreeSet]

/-- Specialized noiseless (`η = 0`) sub-family of Task-1 identifiability. -/
def task1SymLabelNoiseNoiseless_theoremFamily (p : ℕ) [NeZero p] :
    TheoremFamily (Task1SymNoiseIdentQuery p) where
  region := {q | Task.GuardedSymmetricLabelNoise q.κ (relabelTarget q.π) q.η ∧ q.η = 0}
  conclusion := (task1SymLabelNoiseIdentifiable_theoremFamily p).conclusion
  family := .identifiability
  signature := (task1SymLabelNoiseIdentifiable_theoremFamily p).signature
  proved := fun q hq =>
    (task1SymLabelNoiseIdentifiable_theoremFamily p).proved q
      ⟨hq.1, by rw [hq.2]; exact zero_lt_one⟩

/-- **Kernel-checked dominance (`Dominates`)**: full symmetric-label-noise Task-1 identifiability
(`η < 1`) dominates the noiseless (`η = 0`) specialization. -/
theorem task1SymLabelNoiseIdentifiable_dominates_noiseless (p : ℕ) [NeZero p] :
    Dominates
      (task1SymLabelNoiseIdentifiable_theoremFamily p).toClaimSpec
      (task1SymLabelNoiseNoiseless_theoremFamily p).toClaimSpec :=
  ⟨fun _ hq => ⟨hq.1, by rw [hq.2]; exact zero_lt_one⟩, fun _ _ h => h⟩

/-- **Kernel-checked strict dominance (`StrictlyDominates`)**: `η < 1` Task-1 identifiability
strictly dominates `η = 0`, witnessed at `η = 1 / 4`. -/
theorem task1SymLabelNoiseIdentifiable_strictlyDominates_noiseless (p : ℕ) [NeZero p] :
    StrictlyDominates
      (task1SymLabelNoiseIdentifiable_theoremFamily p).toClaimSpec
      (task1SymLabelNoiseNoiseless_theoremFamily p).toClaimSpec := by
  refine ⟨task1SymLabelNoiseIdentifiable_dominates_noiseless p, fun hrev => ?_⟩
  let η : ℝ≥0∞ := ENNReal.ofReal (1 / 4 : ℝ)
  have hη_lt : η < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hη_ne0 : η ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ≥0∞) < η := ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_gt hpos h0
  let q : Task1SymNoiseIdentQuery p :=
    { π := 1
      κ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel (relabelTarget (p := p) 1) η
      η := η
      h := relabelTarget (p := p) 1 }
  have hmem : q ∈ (task1SymLabelNoiseIdentifiable_theoremFamily p).region :=
    ⟨Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded _ hη_lt.le, hη_lt⟩
  exact hη_ne0 (hrev.1 hmem).2

/-- **Tier-A `Witnessed` certificate** for `task1SymLabelNoiseIdentifiable_theoremFamily`. -/
theorem task1SymLabelNoiseIdentifiable_region_witnessed (p : ℕ) [NeZero p] :
    Witnessed (task1SymLabelNoiseIdentifiable_theoremFamily p).region := by
  refine (task1SymLabelNoiseIdentifiable_dominates_noiseless p).witnessed_left ?_
  exact ⟨{ π := 1
           κ := Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel
             (relabelTarget (p := p) 1) 0
           η := 0
           h := relabelTarget (p := p) 1 },
    Theorems.Limits.SymmetricLabelNoise.symLabelNoiseKernel_guarded _ zero_le_one, rfl⟩

/-- **Explicit subsumption of legacy `cm_folded_aperiodic_drop_not_dvd`:**
`countermodel_task2_drop_coprime` immediately yields the existential drop-`¬ q ∣ p` aperiodicity
countermodel, confirming why the duplicate declaration is safely pruned. -/
theorem countermodel_task2_drop_coprime_subsumes_aperiodic :
    ∃ (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      q ∣ p ∧
      ¬ (∀ d : ZMod p, (∀ s : ZMod p, foldMod p q (s + d) = foldMod p q s) ↔ d = 0) := by
  have hcm := countermodel_task2_drop_coprime
  have hdvd : 3 ∣ 6 := hcm.2.1
  have hper : (3 : ZMod 6) ≠ 0 ∧ ∀ s : ZMod 6, foldMod 6 3 (s + 3) = foldMod 6 3 s := hcm.2.2.2.2.1
  have hnot_aper : ¬ (∀ d : ZMod 6, (∀ s : ZMod 6, foldMod 6 3 (s + d) = foldMod 6 3 s) ↔ d = 0) :=
    fun h => hper.1 ((h 3).mp hper.2)
  exact ⟨6, 3, inferInstance, inferInstance, hdvd, hnot_aper⟩

end OpenTheory.Theorems.Instances.ModArith.Witnesses
