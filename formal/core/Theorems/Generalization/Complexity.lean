import Objects.Setup
import Objects.Derived
import Assumptions.Lattice
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Assumptions.Learner.Architecture
import Assumptions.Witnesses
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import StatsMLlib.LearningTheory.UniformDeviation.Confidence
import StatsMLlib.LearningTheory.Rademacher.Dudley
import StatsMLlib.LearningTheory.EmpiricalRiskMinimization.Generalization

/-! # Generalization Through Rademacher Complexity and Dudley's Entropy Integral

Layer 5 (`Theorems.Generalization.Complexity`) grounds the `StatsMLlib` empirical-process
generalization bounds directly onto the Stage 2 spine (`Objects.Setup.BatchSetup`,
`Objects.Derived.{empRademacher, dudleyIntegral, realRisk, realEmpRisk}`,
`Assumptions.World.Sampling.IID`, `Assumptions.Learner.Objective.Bounded01`,
`Assumptions.Learner.Architecture.{SetupPointwiseSeparable, CountableClass}`,
`Assumptions.Witnesses`, `Problems.Guarantees`, and `Problems.Dominance`), with zero unused
`PACBayes` import:

1. **Rademacher uniform deviation** (`rademacher_uniformDeviation_tail` under
   `SetupPointwiseSeparable` — covering both countable classes and continuous `TensorPack` neural
   architectures — plus its `CountableClass` specialization);
2. **Dudley entropy-integral uniform deviation** (`dudley_uniformDeviation_tail` using sign
   symmetrization and `dudleyIntegral_uniformDeviation_tail` written directly in terms of
   `Objects.Derived.dudleyIntegral`, plus `CountableClass` specialization);
3. **Approximate ERM excess-risk tail** (`approxERM_excessRisk_tail` under
   `SetupPointwiseSeparable` and `approxERM_excessRisk_tail_countable` under `CountableClass`);
4. **First-class `Problems.TheoremFamily` exports, kernel-checked `Problems.Dominates` edges**
   (`SetupPointwiseSeparable ⪰ CountableClass`, and sign-symmetrized Dudley `⪰` direct
   `dudleyIntegral` form), and **Tier-A `WellPosed` non-vacuity witnesses** reusing
   `Assumptions.Witnesses.stdUniformIIDSetup`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory EmpiricalProcess.FunctionClass
open OpenTheory.Objects OpenTheory.Objects.Derived
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Witnesses
open OpenTheory.Problems
open scoped ENNReal

namespace OpenTheory.Theorems.Generalization.Complexity

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-! ## 1. Auxiliary Empirical-Process & Entropy-Integral Lemmas -/

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
  exact zero_ne_one h1

private lemma abs_pointLossReal_le_one (s : BatchSetup X Y O Θ U n)
    (hloss : Objective.Bounded01 s.loss) (θ : Θ) (z : X × Y) :
    |pointLossReal s θ z| ≤ 1 := by
  have h01 := hloss (s.model θ z.1) z.2
  have hfin := hloss.finiteValued (s.model θ z.1) z.2
  have h0 : 0 ≤ pointLossReal s θ z := EReal.toReal_nonneg h01.1
  have hcoe : ((pointLossReal s θ z : ℝ) : EReal) = pointLoss s θ z :=
    EReal.coe_toReal hfin.2 hfin.1
  have h1 : pointLossReal s θ z ≤ 1 := by
    have hle : ((pointLossReal s θ z : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := by
      rw [hcoe]
      exact h01.2
    exact EReal.coe_le_coe_iff.mp hle
  rw [abs_of_nonneg h0]
  exact h1

private lemma nonempty_of_pointwiseSeparable {H 𝒳 : Type*} {F : H → 𝒳 → ℝ}
    (hps : PointwiseSeparable F) : Nonempty H := by
  obtain ⟨g, _⟩ := hps
  exact ⟨g 0⟩

private lemma totallyBounded_empiricalFunctionSpace_of_bounded {H 𝒳 : Type*} {n : ℕ}
    (hn : 0 < n) (F : H → 𝒳 → ℝ) (d : Fin n → 𝒳) {b : ℝ}
    (hF : ∀ h z, |F h z| ≤ b) :
    TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F d)) := by
  let eval : EmpiricalFunctionSpace F d → (Fin n → ℝ) := fun q k => F q.index (d k)
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-b) b
  have hK_tb : TotallyBounded K := (isCompact_univ_pi fun _ => isCompact_Icc).totallyBounded
  have hrange_sub : Set.range eval ⊆ K := by
    rintro _ ⟨q, rfl⟩ k _
    exact abs_le.mp (hF q.index (d k))
  have hrange_tb : TotallyBounded (Set.range eval) := hK_tb.subset hrange_sub
  have hdist_le : ∀ q₁ q₂ : EmpiricalFunctionSpace F d, dist q₁ q₂ ≤ dist (eval q₁) (eval q₂) := by
    intro q₁ q₂
    change empiricalDist d (F q₁.index) (F q₂.index) ≤ dist (eval q₁) (eval q₂)
    refine empiricalDist_le_of_abs_sub_le hn d (F q₁.index) (F q₂.index) dist_nonneg fun k => ?_
    simpa [eval, Real.dist_eq] using dist_le_pi_dist (eval q₁) (eval q₂) k
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨u, hu_fin, hu_cov⟩ := Metric.totallyBounded_iff.mp hrange_tb (ε / 2) (half_pos hε)
  let u' : Set (Fin n → ℝ) :=
    {v ∈ u | ∃ q : EmpiricalFunctionSpace F d, eval q ∈ Metric.ball v (ε / 2)}
  have hu'_fin : u'.Finite := hu_fin.subset fun _ hv => hv.1
  have : Finite u' := hu'_fin.to_subtype
  let pick : u' → EmpiricalFunctionSpace F d := fun v => Classical.choose v.2.2
  have hpick : ∀ v : u', dist (eval (pick v)) v.1 < ε / 2 := fun v =>
    Metric.mem_ball.mp (Classical.choose_spec v.2.2)
  refine ⟨Set.range pick, Set.finite_range pick, fun q _ => ?_⟩
  have hmem : eval q ∈ ⋃ v ∈ u, Metric.ball v (ε / 2) := hu_cov ⟨q, rfl⟩
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem ⊢
  obtain ⟨v, hv, hdist⟩ := hmem
  have hv' : v ∈ u' := ⟨hv, ⟨q, Metric.mem_ball.mpr hdist⟩⟩
  refine ⟨pick ⟨v, hv'⟩, ⟨⟨v, hv'⟩, rfl⟩, ?_⟩
  calc
    dist q (pick ⟨v, hv'⟩) ≤ dist (eval q) (eval (pick ⟨v, hv'⟩)) := hdist_le q (pick ⟨v, hv'⟩)
    _ ≤ dist (eval q) v + dist v (eval (pick ⟨v, hv'⟩)) := dist_triangle _ _ _
    _ = dist (eval q) v + dist (eval (pick ⟨v, hv'⟩)) v := by rw [dist_comm v]
    _ < ε / 2 + ε / 2 := add_lt_add hdist (hpick ⟨v, hv'⟩)
    _ = ε := add_halves ε

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb)]
    have hmul : 0 ≤ 2 * Real.sqrt a * Real.sqrt b :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)
    have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

/-- Relating the sign-symmetrized Dudley entropy integral to `Objects.Derived.dudleyIntegral`:
adjoining pointwise negatives adds at most `(D_rad - α) * √(log 2)` to the truncated entropy
integral. -/
theorem signSymmetrization_entropyIntegralTrunc_le (s : BatchSetup X Y O Θ U n)
    (d : Fin n → X × Y)
    (htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (pointLossReal s) d)))
    {α D_rad : ℝ} (hα : 0 < α) (hαD : α ≤ D_rad) :
    entropyIntegralTrunc
      (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d)) α D_rad ≤
      dudleyIntegral s d α D_rad + (D_rad - α) * Real.sqrt (Real.log 2) := by
  have htb_sym := signSymmetrization_totallyBounded (F := pointLossReal s) (S := d) htb
  rw [entropyIntegralTrunc_eq_intervalIntegral htb_sym hα hαD]
  unfold dudleyIntegral
  rw [entropyIntegralTrunc_eq_intervalIntegral htb hα hαD]
  have hmin : 0 < min α D_rad := by simpa [min_eq_left hαD] using hα
  have hint_sym_sqrt : IntervalIntegrable
      (fun x => sqrtEntropy x
        (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d)))
      MeasureTheory.volume α D_rad :=
    sqrtEntropy_intervalIntegrable_of_totallyBounded htb_sym hmin
  have hint_orig_sqrt : IntervalIntegrable
      (fun x => sqrtEntropy x
        (Set.univ : Set (EmpiricalFunctionSpace (pointLossReal s) d)))
      MeasureTheory.volume α D_rad :=
    sqrtEntropy_intervalIntegrable_of_totallyBounded htb hmin
  have hcongr_sym : Set.EqOn
      (fun x => Real.sqrt (Real.log (coveringNumberNat htb_sym x)))
      (fun x => sqrtEntropy x
        (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d)))
      (Set.uIcc α D_rad) := by
    intro x hx
    rw [Set.uIcc_of_le hαD] at hx
    exact (sqrtEntropy_eq_sqrt_log_coveringNumberNat htb_sym (lt_of_lt_of_le hα hx.1)).symm
  have hcongr_orig : Set.EqOn
      (fun x => Real.sqrt (Real.log (coveringNumberNat htb x)))
      (fun x => sqrtEntropy x
        (Set.univ : Set (EmpiricalFunctionSpace (pointLossReal s) d)))
      (Set.uIcc α D_rad) := by
    intro x hx
    rw [Set.uIcc_of_le hαD] at hx
    exact (sqrtEntropy_eq_sqrt_log_coveringNumberNat htb (lt_of_lt_of_le hα hx.1)).symm
  have hint_sym : IntervalIntegrable
      (fun x => Real.sqrt (Real.log (coveringNumberNat htb_sym x)))
      MeasureTheory.volume α D_rad :=
    hint_sym_sqrt.congr fun x hx => (hcongr_sym (Set.Ioc_subset_Icc_self.trans
      (by rw [Set.uIcc_of_le hαD]) (by rwa [Set.uIoc_of_le hαD] at hx))).symm
  have hint_orig : IntervalIntegrable
      (fun x => Real.sqrt (Real.log (coveringNumberNat htb x)))
      MeasureTheory.volume α D_rad :=
    hint_orig_sqrt.congr fun x hx => (hcongr_orig (Set.Ioc_subset_Icc_self.trans
      (by rw [Set.uIcc_of_le hαD]) (by rwa [Set.uIoc_of_le hαD] at hx))).symm
  have hpt : ∀ x ∈ Set.Icc α D_rad,
      Real.sqrt (Real.log (coveringNumberNat htb_sym x)) ≤
        Real.sqrt (Real.log (coveringNumberNat htb x)) + Real.sqrt (Real.log 2) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hα hx.1
    have hcov := coveringNumberNat_signSymmetrization_le_two_mul htb hx_pos
    rcases Nat.eq_zero_or_pos (coveringNumberNat htb x) with hk0 | hkpos
    · have hsym0 : coveringNumberNat htb_sym x = 0 := by omega
      simp only [hsym0, hk0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero, zero_add]
      exact Real.sqrt_nonneg _
    · rcases Nat.eq_zero_or_pos (coveringNumberNat htb_sym x) with hs0 | hspos
      · simp only [hs0, Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
        exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have hs_posR : (0 : ℝ) < coveringNumberNat htb_sym x := Nat.cast_pos.mpr hspos
        have hk_posR : (0 : ℝ) < coveringNumberNat htb x := Nat.cast_pos.mpr hkpos
        have hk_ge1 : (1 : ℝ) ≤ coveringNumberNat htb x := by exact_mod_cast hkpos
        have hlog_le : Real.log (coveringNumberNat htb_sym x) ≤
            Real.log (coveringNumberNat htb x) + Real.log 2 := by
          have hcast : (coveringNumberNat htb_sym x : ℝ) ≤ 2 * (coveringNumberNat htb x : ℝ) := by
            exact_mod_cast hcov
          calc Real.log (coveringNumberNat htb_sym x)
              ≤ Real.log (2 * (coveringNumberNat htb x : ℝ)) := Real.log_le_log hs_posR hcast
            _ = Real.log 2 + Real.log (coveringNumberNat htb x) :=
                Real.log_mul two_ne_zero hk_posR.ne'
            _ = Real.log (coveringNumberNat htb x) + Real.log 2 := add_comm _ _
        calc Real.sqrt (Real.log (coveringNumberNat htb_sym x))
            ≤ Real.sqrt (Real.log (coveringNumberNat htb x) + Real.log 2) :=
              Real.sqrt_le_sqrt hlog_le
          _ ≤ Real.sqrt (Real.log (coveringNumberNat htb x)) + Real.sqrt (Real.log 2) :=
              sqrt_add_le_add_sqrt (Real.log_nonneg hk_ge1)
                (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hmono := intervalIntegral.integral_mono_on hαD hint_sym
    (hint_orig.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add hint_orig intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono

/-! ## 2. Rademacher & Dudley Uniform Deviation and Approximate ERM Excess Risk -/

/-- **Uniform deviation through Rademacher complexity (`SetupPointwiseSeparable`)**:
on IID data with `[0, 1]`-bounded loss and a pointwise-separable loss class (covering countable
classes and continuous `TensorPack` neural networks), if `empRademacher s d ≤ C` for all datasets
`d`, then with probability at least `1 - δ` every parameter has
`|realEmpRisk s d θ - realRisk s θ| < 2 * C + √(2 * log (1 / δ) / n)`. -/
theorem rademacher_uniformDeviation_tail (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hps : Architecture.SetupPointwiseSeparable s) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {C : ℝ} (hC : ∀ d : Fin n → X × Y, empRademacher s d ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
      |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ := by
  have : Nonempty Θ := nonempty_of_pointwiseSeparable hps
  have : Nonempty (X × Y) := nonempty_of_prob (dataLaw s)
  have hbound : ∀ θ z, |pointLossReal s θ z| ≤ 1 := abs_pointLossReal_le_one s hloss
  have htail := uniform_deviation_tail_bound_pointwiseSeparable_of_empirical_le_delta
    (μ := dataLaw s) hn (pointLossReal s) hmeas id measurable_id
    (b := 1) (C := C) (δ := δ) zero_lt_one hbound hps hC hδ hδ1
  rw [hS, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans htail
  intro d hd
  rcases hd with ⟨θ, hθ⟩
  change 2 * C + deterministicConfidenceRadius 1 δ n ≤
    uniformDeviation n (pointLossReal s) (dataLaw s) id d
  have hrad : deterministicConfidenceRadius 1 δ n = Real.sqrt (2 * Real.log (1 / δ) / n) := by
    simp [deterministicConfidenceRadius, confidenceRadius]
  rw [hrad]
  have hle : |realEmpRisk s d θ - realRisk s θ| ≤
      uniformDeviation n (pointLossReal s) (dataLaw s) id d :=
    riskDeviation_le_uniformDeviation
      (bddAbove_range_riskDeviation (μ := dataLaw s) (Z := id) hn
        (fun θ' => (hmeas θ').comp measurable_id) hbound d) θ
  exact hθ.trans hle

/-- **Countable-class specialization of Rademacher uniform deviation** (handling empty `Θ` too). -/
theorem rademacher_uniformDeviation_tail_countable (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {C : ℝ} (hC : ∀ d : Fin n → X × Y, empRademacher s d ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
      |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ := by
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    exact rademacher_uniformDeviation_tail s hS hloss (hcount.pointwiseSeparableClass s.loss)
      hmeas hn hC hδ hδ1
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : {d : Fin n → X × Y | ∃ θ : Θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} = ∅ := by
      ext d
      simp
    rw [hempty, measure_empty]
    exact zero_le

/-- **Uniform deviation through Dudley's entropy integral (`SetupPointwiseSeparable`)**:
for every truncation `0 < α < 1 / 2`, with probability at least `1 - δ` every parameter satisfies
`|realEmpRisk s d θ - realRisk s θ| < 2 * D(d) + 3 * √(2 * log (2 / δ) / n)`, where `D(d)` is the
truncated Dudley entropy estimate of the sign-symmetrized empirical loss class. -/
theorem dudley_uniformDeviation_tail (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hps : Architecture.SetupPointwiseSeparable s) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ,
      2 * (4 * α + 12 / Real.sqrt n *
          entropyIntegralTrunc
            (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d))
            α (1 / 2)) +
        3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
      |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ := by
  have : Nonempty Θ := nonempty_of_pointwiseSeparable hps
  have : Nonempty (X × Y) := nonempty_of_prob (dataLaw s)
  have hbound : ∀ θ z, |pointLossReal s θ z| ≤ 1 := abs_pointLossReal_le_one s hloss
  have htb : ∀ d : Fin n → X × Y,
      TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (pointLossReal s) d)) := fun d =>
    totallyBounded_empiricalFunctionSpace_of_bounded hn (pointLossReal s) d hbound
  have hnorm : ∀ (d : Fin n → X × Y) (θ : Θ), empiricalNorm d (pointLossReal s θ) ≤ 1 :=
    fun d θ => empiricalNorm_le_of_abs_le hn d (pointLossReal s θ) zero_le_one fun k =>
      hbound θ (d k)
  have htail := uniform_deviation_tail_bound_pointwiseSeparable_of_dudley_delta
    (μ := dataLaw s) (pointLossReal s) hmeas id measurable_id
    (b := 1) (c := 1) (α := α) zero_lt_one hbound hps hn hα hα2 htb hnorm hδ hδ1
  rw [hS, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans htail
  intro d hd
  rcases hd with ⟨θ, hθ⟩
  change 2 * dudleyEntropyEstimate (pointLossReal s) d (htb d) α 1 +
      3 * (1 * Real.sqrt (2 * Real.log (2 / δ) / n)) ≤
    uniformDeviation n (pointLossReal s) (dataLaw s) id d
  rw [dudleyEntropyEstimate_eq_entropyIntegralTrunc (pointLossReal s) d (htb d) hα hα2.le, one_mul]
  have hle : |realEmpRisk s d θ - realRisk s θ| ≤
      uniformDeviation n (pointLossReal s) (dataLaw s) id d :=
    riskDeviation_le_uniformDeviation
      (bddAbove_range_riskDeviation (μ := dataLaw s) (Z := id) hn
        (fun θ' => (hmeas θ').comp measurable_id) hbound d) θ
  exact hθ.trans hle

/-- **Direct `Objects.Derived.dudleyIntegral` uniform deviation bound**: eliminates sign
symmetrization explicitly via `signSymmetrization_entropyIntegralTrunc_le`, expressing the
generalization bound directly in terms of `Objects.Derived.dudleyIntegral s d α (1 / 2)`. -/
theorem dudleyIntegral_uniformDeviation_tail (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hps : Architecture.SetupPointwiseSeparable s) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ,
      2 * (4 * α + 12 / Real.sqrt n *
          (dudleyIntegral s d α (1 / 2) + (1 / 2 - α) * Real.sqrt (Real.log 2))) +
        3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
      |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ := by
  have hbound : ∀ θ z, |pointLossReal s θ z| ≤ 1 := abs_pointLossReal_le_one s hloss
  refine (measure_mono ?_).trans
    (dudley_uniformDeviation_tail s hS hloss hps hmeas hn hα hα2 hδ hδ1)
  rintro d ⟨θ, hθ⟩
  refine ⟨θ, le_trans ?_ hθ⟩
  have htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (pointLossReal s) d)) :=
    totallyBounded_empiricalFunctionSpace_of_bounded hn (pointLossReal s) d hbound
  have hent := signSymmetrization_entropyIntegralTrunc_le s d htb hα hα2.le
  have hfac : 0 ≤ 12 / Real.sqrt n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hent hfac
  linarith

/-- **Countable-class specialization of Dudley's uniform deviation bound** (handling empty `Θ`). -/
theorem dudley_uniformDeviation_tail_countable (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | ∃ θ,
      2 * (4 * α + 12 / Real.sqrt n *
          entropyIntegralTrunc
            (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d))
            α (1 / 2)) +
        3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
      |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ := by
  by_cases hΘ : Nonempty Θ
  · have : Nonempty Θ := hΘ
    exact dudley_uniformDeviation_tail s hS hloss (hcount.pointwiseSeparableClass s.loss)
      hmeas hn hα hα2 hδ hδ1
  · have : IsEmpty Θ := not_nonempty_iff.mp hΘ
    have hempty : {d : Fin n → X × Y | ∃ θ : Θ,
        2 * (4 * α + 12 / Real.sqrt n *
            entropyIntegralTrunc
              (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d))
              α (1 / 2)) +
          3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} = ∅ := by
      ext d
      simp
    rw [hempty, measure_empty]
    exact zero_le

/-- **Excess risk of an approximate empirical risk minimizer (`SetupPointwiseSeparable`)**:
if `A` returns an `η`-approximate ERM on every dataset and `empRademacher s d ≤ C d`, then
against any fixed comparator `θstar`, with probability at least `1 - δ`,
`realRisk s (A d) - realRisk s θstar < 4 * C d + 6 * √(2 * log (2 / δ) / n) + η`. -/
theorem approxERM_excessRisk_tail (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hps : Architecture.SetupPointwiseSeparable s) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {η : ℝ} (A : (Fin n → X × Y) → Θ)
    (hA : ∀ d θ, realEmpRisk s d (A d) ≤ realEmpRisk s d θ + η)
    (C : (Fin n → X × Y) → ℝ) (hC : ∀ d, empRademacher s d ≤ C d)
    (θstar : Θ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | 4 * C d + 6 * Real.sqrt (2 * Real.log (2 / δ) / n) + η ≤
      realRisk s (A d) - realRisk s θstar} ≤ ENNReal.ofReal δ := by
  have : Nonempty Θ := ⟨θstar⟩
  have : Nonempty (X × Y) := nonempty_of_prob (dataLaw s)
  have hbound : ∀ θ z, |pointLossReal s θ z| ≤ 1 := abs_pointLossReal_le_one s hloss
  have hA' : ∀ d, IsApproxERM η n (pointLossReal s) d (A d) := fun d θ => hA d θ
  have htail := approxERM_excessRisk_tail_bound_pointwiseSeparable_of_sample_empirical_le_delta
    (μ := dataLaw s) hn (pointLossReal s) hmeas id measurable_id C
    (b := 1) (η := η) (δ := δ) zero_lt_one hbound hps A hA' hC θstar hδ hδ1
  rw [hS, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans htail
  intro d hd
  change 4 * C d + 6 * sampleConfidenceRadius 1 δ n + η ≤
    excessRisk (pointLossReal s) (dataLaw s) id (A d) θstar
  have hrad : sampleConfidenceRadius 1 δ n = Real.sqrt (2 * Real.log (2 / δ) / n) := by
    simp [sampleConfidenceRadius, confidenceRadius]
  rw [hrad]
  exact hd

/-- **Countable-class specialization of approximate ERM excess risk**. -/
theorem approxERM_excessRisk_tail_countable (s : BatchSetup X Y O Θ U n)
    [IsProbabilityMeasure (dataLaw s)]
    (hS : Sampling.IID (dataLaw s) s.sampling) (hloss : Objective.Bounded01 s.loss)
    (hcount : Architecture.CountableClass s.model) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    (hn : 0 < n) {η : ℝ} (A : (Fin n → X × Y) → Θ)
    (hA : ∀ d θ, realEmpRisk s d (A d) ≤ realEmpRisk s d θ + η)
    (C : (Fin n → X × Y) → ℝ) (hC : ∀ d, empRademacher s d ≤ C d)
    (θstar : Θ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {d | 4 * C d + 6 * Real.sqrt (2 * Real.log (2 / δ) / n) + η ≤
      realRisk s (A d) - realRisk s θstar} ≤ ENNReal.ofReal δ := by
  have : Nonempty Θ := ⟨θstar⟩
  exact approxERM_excessRisk_tail s hS hloss (hcount.pointwiseSeparableClass s.loss)
    hmeas hn A hA C hC θstar hδ hδ1

/-! ## 3. First-Class `TheoremFamily` Exports & Kernel-Checked `Dominates` Edges -/

section TheoremFamiliesAndDominance

private def complexityGenSig : GuaranteeSignature :=
  { observable := .generalization
    operator := .valueBound
    quantifier := .highProb
    modality := .upper }

/-- Base region for pointwise-separable bounded-`[0, 1]` IID batch setups. -/
def pointwiseSeparableRegion : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.Bounded01 s.loss ∧
       Architecture.SetupPointwiseSeparable s ∧
       (∀ θ, Measurable (pointLossReal s θ))}

/-- Sub-region of nonempty countable-class bounded-`[0, 1]` IID batch setups. -/
def countableNonemptyRegion [Nonempty Θ] : BatchRegion X Y O Θ U n :=
  {s | IsProbabilityMeasure (dataLaw s) ∧
       Sampling.IID (dataLaw s) s.sampling ∧
       Objective.Bounded01 s.loss ∧
       Architecture.CountableClass s.model ∧
       (∀ θ, Measurable (pointLossReal s θ))}

theorem countableNonemptyRegion_subset_pointwiseSeparable [Nonempty Θ] :
    (countableNonemptyRegion : BatchRegion X Y O Θ U n) ⊆ pointwiseSeparableRegion := by
  rintro s ⟨hprob, hS, hloss, hcount, hmeas⟩
  exact ⟨hprob, hS, hloss, hcount.pointwiseSeparableClass s.loss, hmeas⟩

/-- Rademacher uniform-deviation `TheoremFamily` (`SetupPointwiseSeparable`). -/
def rademacherUniformDeviationFamily (hn : 0 < n) (C : ℝ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pointwiseSeparableRegion ∩ {s | ∀ d, empRademacher s d ≤ C}
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := complexityGenSig
  proved := fun s ⟨⟨hprob, hS, hloss, hps, hmeas⟩, hC⟩ _ hδ hδ1 =>
    @rademacher_uniformDeviation_tail X Y O Θ U _ _ _ n s hprob hS hloss hps hmeas hn C hC _ hδ hδ1

/-- Countable-class Rademacher uniform-deviation `TheoremFamily`. -/
def rademacherCountableFamily [Nonempty Θ] (hn : 0 < n) (C : ℝ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := countableNonemptyRegion ∩ {s | ∀ d, empRademacher s d ≤ C}
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | ∃ θ, 2 * C + Real.sqrt (2 * Real.log (1 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := complexityGenSig
  proved := fun s ⟨⟨hprob, hS, hloss, hcount, hmeas⟩, hC⟩ _ hδ hδ1 =>
    @rademacher_uniformDeviation_tail_countable X Y O Θ U _ _ _ n s hprob hS hloss hcount hmeas
      hn C hC _ hδ hδ1

/-- **Kernel-checked dominance**: `SetupPointwiseSeparable` Rademacher uniform deviation
dominates the `CountableClass` Rademacher theorem. -/
theorem rademacherPointwiseSeparable_dominates_countable [Nonempty Θ] (hn : 0 < n) (C : ℝ) :
    Dominates
      (rademacherUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn C).toClaimSpec
      (rademacherCountableFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn C).toClaimSpec :=
  ⟨Set.inter_subset_inter_left _ countableNonemptyRegion_subset_pointwiseSeparable,
    fun _ _ h => h⟩

/-- Sign-symmetrized Dudley entropy-integral `TheoremFamily` (`SetupPointwiseSeparable`). -/
def dudleyUniformDeviationFamily (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pointwiseSeparableRegion
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | ∃ θ,
        2 * (4 * α + 12 / Real.sqrt n *
            entropyIntegralTrunc
              (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d))
              α (1 / 2)) +
          3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := complexityGenSig
  proved := fun s ⟨hprob, hS, hloss, hps, hmeas⟩ _ hδ hδ1 =>
    @dudley_uniformDeviation_tail X Y O Θ U _ _ _ n s hprob hS hloss hps hmeas hn α hα hα2 _ hδ hδ1

/-- Direct `Objects.Derived.dudleyIntegral` `TheoremFamily` (`SetupPointwiseSeparable`). -/
def dudleyIntegralUniformDeviationFamily (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pointwiseSeparableRegion
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | ∃ θ,
        2 * (4 * α + 12 / Real.sqrt n *
            (dudleyIntegral s d α (1 / 2) + (1 / 2 - α) * Real.sqrt (Real.log 2))) +
          3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := complexityGenSig
  proved := fun s ⟨hprob, hS, hloss, hps, hmeas⟩ _ hδ hδ1 =>
    @dudleyIntegral_uniformDeviation_tail X Y O Θ U _ _ _ n s hprob hS hloss hps hmeas hn α hα hα2
      _ hδ hδ1

/-- Countable-class Dudley entropy-integral `TheoremFamily`. -/
def dudleyCountableFamily [Nonempty Θ] (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := countableNonemptyRegion
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | ∃ θ,
        2 * (4 * α + 12 / Real.sqrt n *
            entropyIntegralTrunc
              (Set.univ : Set (EmpiricalFunctionSpace (signSymmetrization (pointLossReal s)) d))
              α (1 / 2)) +
          3 * Real.sqrt (2 * Real.log (2 / δ) / n) ≤
        |realEmpRisk s d θ - realRisk s θ|} ≤ ENNReal.ofReal δ
  family := .generalization
  signature := complexityGenSig
  proved := fun s ⟨hprob, hS, hloss, hcount, hmeas⟩ _ hδ hδ1 =>
    @dudley_uniformDeviation_tail_countable X Y O Θ U _ _ _ n s hprob hS hloss hcount hmeas hn α
      hα hα2 _ hδ hδ1

/-- **Kernel-checked dominance**: sign-symmetrized Dudley dominates the direct
`Objects.Derived.dudleyIntegral` tail bound (same region, tighter complexity term). -/
theorem dudley_dominates_dudleyIntegral (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    Dominates
      (dudleyUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn hα hα2).toClaimSpec
      (dudleyIntegralUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn hα hα2).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s ⟨_, _, hloss, _, _⟩ hdud δ hδ hδ1 => ?_⟩
  have hbound : ∀ θ z, |pointLossReal s θ z| ≤ 1 := abs_pointLossReal_le_one s hloss
  refine (measure_mono ?_).trans (hdud δ hδ hδ1)
  rintro d ⟨θ, hθ⟩
  refine ⟨θ, le_trans ?_ hθ⟩
  have htb : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace (pointLossReal s) d)) :=
    totallyBounded_empiricalFunctionSpace_of_bounded hn (pointLossReal s) d hbound
  have hent := signSymmetrization_entropyIntegralTrunc_le s d htb hα hα2.le
  have hfac : 0 ≤ 12 / Real.sqrt n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hent hfac
  linarith

/-- **Kernel-checked dominance**: `SetupPointwiseSeparable` Dudley dominates `CountableClass` Dudley. -/
theorem dudleyPointwiseSeparable_dominates_countable [Nonempty Θ] (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    Dominates
      (dudleyUniformDeviationFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn hα hα2).toClaimSpec
      (dudleyCountableFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) hn hα hα2).toClaimSpec :=
  ⟨countableNonemptyRegion_subset_pointwiseSeparable, fun _ _ h => h⟩

/-- Approximate ERM excess-risk `TheoremFamily` (`SetupPointwiseSeparable`). -/
def approxERMExcessRiskFamily (hn : 0 < n) (η : ℝ)
    (A : (Fin n → X × Y) → Θ) (C : (Fin n → X × Y) → ℝ) (θstar : Θ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := pointwiseSeparableRegion ∩
    {s | (∀ d θ, realEmpRisk s d (A d) ≤ realEmpRisk s d θ + η) ∧
         (∀ d, empRademacher s d ≤ C d)}
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | 4 * C d + 6 * Real.sqrt (2 * Real.log (2 / δ) / n) + η ≤
        realRisk s (A d) - realRisk s θstar} ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s ⟨⟨hprob, hS, hloss, hps, hmeas⟩, hA, hC⟩ _ hδ hδ1 =>
    @approxERM_excessRisk_tail X Y O Θ U _ _ _ n s hprob hS hloss hps hmeas hn η A hA C hC
      θstar _ hδ hδ1

/-- Countable-class approximate ERM excess-risk `TheoremFamily`. -/
def approxERMCountableFamily (hn : 0 < n) (η : ℝ)
    (A : (Fin n → X × Y) → Θ) (C : (Fin n → X × Y) → ℝ) (θstar : Θ) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := @countableNonemptyRegion X Y O Θ U _ _ _ n ⟨θstar⟩ ∩
    {s | (∀ d θ, realEmpRisk s d (A d) ≤ realEmpRisk s d θ + η) ∧
         (∀ d, empRademacher s d ≤ C d)}
  conclusion := fun s =>
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      s.sampling {d | 4 * C d + 6 * Real.sqrt (2 * Real.log (2 / δ) / n) + η ≤
        realRisk s (A d) - realRisk s θstar} ≤ ENNReal.ofReal δ
  family := .generalization
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s ⟨⟨hprob, hS, hloss, hcount, hmeas⟩, hA, hC⟩ _ hδ hδ1 =>
    @approxERM_excessRisk_tail_countable X Y O Θ U _ _ _ n s hprob hS hloss hcount hmeas hn η A
      hA C hC θstar _ hδ hδ1

/-- **Kernel-checked dominance**: `SetupPointwiseSeparable` approximate ERM excess risk dominates
its `CountableClass` specialization. -/
theorem approxERMPointwiseSeparable_dominates_countable (hn : 0 < n) (η : ℝ)
    (A : (Fin n → X × Y) → Θ) (C : (Fin n → X × Y) → ℝ) (θstar : Θ) :
    Dominates
      (approxERMExcessRiskFamily (X := X) (Y := Y) (O := O) (U := U) hn η A C θstar).toClaimSpec
      (approxERMCountableFamily (X := X) (Y := Y) (O := O) (U := U) hn η A C θstar).toClaimSpec :=
  ⟨Set.inter_subset_inter_left _ (@countableNonemptyRegion_subset_pointwiseSeparable X Y O Θ U
      _ _ _ n ⟨θstar⟩),
    fun _ _ h => h⟩

end TheoremFamiliesAndDominance

/-! ## 4. Concrete Well-Posed Non-Vacuity Witnesses (Reusing `Assumptions.Witnesses`) -/

section ComplexityWitnesses

theorem empRademacher_le_one_of_bounded01 (s : BatchSetup X Y O Θ U n) [Nonempty Θ]
    (hloss : Objective.Bounded01 s.loss) (hn : 0 < n) (d : Fin n → X × Y) :
    empRademacher s d ≤ 1 := by
  unfold empRademacher empiricalRademacherComplexity
  have hbound : ∀ θ z, |pointLossReal s θ z| ≤ 1 := abs_pointLossReal_le_one s hloss
  have hterm : ∀ σ : Signs n,
      (⨆ θ, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * pointLossReal s θ (d k)|) ≤ 1 := by
    intro σ
    refine ciSup_le fun θ => ?_
    refine abs_normalized_fin_sum_le hn (fun k z => (σ k : ℝ) * pointLossReal s θ z) d fun k z => ?_
    have hσ : |(σ k : ℝ)| = 1 := by
      have hk := (σ k).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h <;> simp [h]
    rw [abs_mul, hσ, one_mul]
    exact hbound θ z
  calc
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ θ, |(n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * pointLossReal s θ (d k)|
      ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ _σ : Signs n, (1 : ℝ) := by
        gcongr with σ _
        exact hterm σ
    _ = 1 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Concrete `WellPosedWitnessed` non-vacuity certificate for `rademacherUniformDeviationFamily`
using `Assumptions.Witnesses.stdUniformIIDSetup 1` (`C = 1`). -/
theorem rademacher_uniformDeviation_tail_witness :
    WellPosedWitnessed
      (rademacherUniformDeviationFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
        (U := Bool) Nat.zero_lt_one 1).region ∧
    (stdUniformIIDSetup 1).sampling
      {d | ∃ θ, 2 * (1 : ℝ) + Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) / (1 : ℕ)) ≤
        |realEmpRisk (stdUniformIIDSetup 1) d θ - realRisk (stdUniformIIDSetup 1) θ|} ≤
      ENNReal.ofReal (1 / 2) := by
  have hwp := stdUniformIIDSetup_wellPosed 1
  have hprob : IsProbabilityMeasure (dataLaw (stdUniformIIDSetup 1)) :=
    hwp.isProbabilityMeasure_dataLaw
  have hS := stdUniformIIDSetup_iid 1
  have hloss := stdUniformIIDSetup_bounded01 1
  have hps : Architecture.SetupPointwiseSeparable (stdUniformIIDSetup 1) :=
    (stdUniformIIDSetup_finiteClass 1).countableClass.pointwiseSeparableClass _
  have hmeas : ∀ θ, Measurable (pointLossReal (stdUniformIIDSetup 1) θ) :=
    fun _ => measurable_of_countable _
  have hC : ∀ d, empRademacher (stdUniformIIDSetup 1) d ≤ 1 :=
    empRademacher_le_one_of_bounded01 (stdUniformIIDSetup 1) hloss Nat.zero_lt_one
  refine ⟨⟨stdUniformIIDSetup 1, ⟨⟨hprob, hS, hloss, hps, hmeas⟩, hC⟩, hwp⟩, ?_⟩
  exact rademacher_uniformDeviation_tail (stdUniformIIDSetup 1) hS hloss hps hmeas
    Nat.zero_lt_one hC (δ := 1 / 2) (by norm_num) (by norm_num)

/-- Concrete `WellPosedWitnessed` non-vacuity certificate for `dudleyUniformDeviationFamily` and
`dudleyIntegralUniformDeviationFamily` at `α = 1 / 4`, `δ = 1 / 2`. -/
theorem dudley_uniformDeviation_tail_witness :
    WellPosedWitnessed
      (dudleyIntegralUniformDeviationFamily (X := Bool) (Y := Bool) (O := Bool) (Θ := Bool)
        (U := Bool) Nat.zero_lt_one (α := 1 / 4) (by norm_num) (by norm_num)).region ∧
    (stdUniformIIDSetup 1).sampling
      {d | ∃ θ,
        2 * (4 * (1 / 4 : ℝ) + 12 / Real.sqrt (1 : ℕ) *
            (dudleyIntegral (stdUniformIIDSetup 1) d (1 / 4) (1 / 2) +
              (1 / 2 - 1 / 4) * Real.sqrt (Real.log 2))) +
          3 * Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℕ)) ≤
        |realEmpRisk (stdUniformIIDSetup 1) d θ - realRisk (stdUniformIIDSetup 1) θ|} ≤
      ENNReal.ofReal (1 / 2) := by
  have hwp := stdUniformIIDSetup_wellPosed 1
  have hprob : IsProbabilityMeasure (dataLaw (stdUniformIIDSetup 1)) :=
    hwp.isProbabilityMeasure_dataLaw
  have hS := stdUniformIIDSetup_iid 1
  have hloss := stdUniformIIDSetup_bounded01 1
  have hps : Architecture.SetupPointwiseSeparable (stdUniformIIDSetup 1) :=
    (stdUniformIIDSetup_finiteClass 1).countableClass.pointwiseSeparableClass _
  have hmeas : ∀ θ, Measurable (pointLossReal (stdUniformIIDSetup 1) θ) :=
    fun _ => measurable_of_countable _
  refine ⟨⟨stdUniformIIDSetup 1, ⟨hprob, hS, hloss, hps, hmeas⟩, hwp⟩, ?_⟩
  exact dudleyIntegral_uniformDeviation_tail (stdUniformIIDSetup 1) hS hloss hps hmeas
    Nat.zero_lt_one (α := 1 / 4) (by norm_num) (by norm_num) (δ := 1 / 2)
    (by norm_num) (by norm_num)

/-- Concrete exact empirical risk minimizer on `stdUniformIIDSetup 1`. -/
def boolSingleSampleERM (d : Fin 1 → Bool × Bool) : Bool :=
  if (d 0).1 = (d 0).2 then true else false

/-- Concrete `WellPosedWitnessed` non-vacuity certificate for `approxERMExcessRiskFamily` with
exact ERM (`η = 0`), `C d = 1`, `θstar = true`, and `δ = 1 / 2`. -/
theorem approxERM_excessRisk_tail_witness :
    WellPosedWitnessed
      (approxERMExcessRiskFamily (X := Bool) (Y := Bool) (O := Bool) (U := Bool)
        Nat.zero_lt_one 0 boolSingleSampleERM (fun _ => 1) true).region ∧
    (stdUniformIIDSetup 1).sampling
      {d | 4 * (1 : ℝ) + 6 * Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℕ)) + 0 ≤
        realRisk (stdUniformIIDSetup 1) (boolSingleSampleERM d) -
          realRisk (stdUniformIIDSetup 1) true} ≤
      ENNReal.ofReal (1 / 2) := by
  have hwp := stdUniformIIDSetup_wellPosed 1
  have hprob : IsProbabilityMeasure (dataLaw (stdUniformIIDSetup 1)) :=
    hwp.isProbabilityMeasure_dataLaw
  have hS := stdUniformIIDSetup_iid 1
  have hloss := stdUniformIIDSetup_bounded01 1
  have hps : Architecture.SetupPointwiseSeparable (stdUniformIIDSetup 1) :=
    (stdUniformIIDSetup_finiteClass 1).countableClass.pointwiseSeparableClass _
  have hmeas : ∀ θ, Measurable (pointLossReal (stdUniformIIDSetup 1) θ) :=
    fun _ => measurable_of_countable _
  have hA : ∀ d θ, realEmpRisk (stdUniformIIDSetup 1) d (boolSingleSampleERM d) ≤
      realEmpRisk (stdUniformIIDSetup 1) d θ + 0 := by
    intro d θ
    have h0 : realEmpRisk (stdUniformIIDSetup 1) d (boolSingleSampleERM d) = 0 := by
      simp only [realEmpRisk, StatLean.StatisticalLearning.empRisk, pointLossReal, pointLoss,
        stdUniformIIDSetup, stdBoolModel, stdBoolZeroOneLoss, boolSingleSampleERM, Fin.sum_univ_one]
      cases h1 : (d 0).1 <;> cases h2 : (d 0).2 <;> simp
    have hnonneg : 0 ≤ realEmpRisk (stdUniformIIDSetup 1) d θ := by
      simp only [realEmpRisk, StatLean.StatisticalLearning.empRisk, Fin.sum_univ_one,
        Nat.cast_one, inv_one, one_mul]
      exact EReal.toReal_nonneg (hloss _ _).1
    linarith
  have hC : ∀ d, empRademacher (stdUniformIIDSetup 1) d ≤ 1 :=
    empRademacher_le_one_of_bounded01 (stdUniformIIDSetup 1) hloss Nat.zero_lt_one
  refine ⟨⟨stdUniformIIDSetup 1, ⟨⟨hprob, hS, hloss, hps, hmeas⟩, hA, hC⟩, hwp⟩, ?_⟩
  exact approxERM_excessRisk_tail (stdUniformIIDSetup 1) hS hloss hps hmeas
    Nat.zero_lt_one boolSingleSampleERM hA (fun _ => 1) hC true (δ := 1 / 2)
    (by norm_num) (by norm_num)

end ComplexityWitnesses

end OpenTheory.Theorems.Generalization.Complexity
