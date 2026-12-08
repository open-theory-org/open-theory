import Foundations.Probability.TotalVariation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Wasserstein distances (`W₁`, `W₂`) and Kantorovich–Rubinstein duality

Defines couplings `IsCoupling` and optimal-transport Wasserstein distances `wasserstein1`,
`wasserstein2Sq`, and `wasserstein2` on `[PseudoEMetricSpace X] [MeasurableSpace X]`, proving:
* Basic coupling algebra (`isCoupling_prod`, `isCoupling_swap`, `isCoupling_diag`,
  `IsCoupling.isProbabilityMeasure`);
* Symmetry and reflexivity (`wasserstein1_self`, `wasserstein1_comm`, `wasserstein2Sq_self`,
  `wasserstein2_self`, `wasserstein2Sq_comm`, `wasserstein2_comm`);
* **Kantorovich–Rubinstein duality direction** (`abs_integral_sub_le_lipschitz_mul_wasserstein1`
  and `abs_integral_sub_le_lipschitz_mul_wasserstein1_of_bounded`):
  `ENNReal.ofReal |∫ f dμ - ∫ f dν| ≤ L * W₁(μ, ν)` for `L`-Lipschitz functions;
* **Maximal TV coupling & bounded-diameter bounds** (`wasserstein1_le_diam_mul_tvDist`,
  `wasserstein2Sq_le_diam_sq_mul_tvDist`): `W₁(μ, ν) ≤ D * tvDist μ ν` and
  `W₂²(μ, ν) ≤ D² * tvDist μ ν` whenever `edist x y ≤ D`;
* **Order comparison** (`wasserstein1_le_wasserstein2`): `W₁(μ, ν) ≤ W₂(μ, ν)` for probability
  measures when `edist` is measurable on `X × X`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OpenTheory.Probability

/-! ## Couplings -/

section Couplings

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A coupling of two measures `μ` on `X` and `ν` on `Y` is a joint measure `γ` on `X × Y`
whose first and second marginals are `μ` and `ν`. -/
def IsCoupling (μ : Measure X) (ν : Measure Y) (γ : Measure (X × Y)) : Prop :=
  γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

/-- The product measure of two probability measures is a coupling. -/
theorem isCoupling_prod (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling μ ν (μ.prod ν) :=
  ⟨Measure.fst_prod, Measure.snd_prod⟩

/-- Swapping coordinates turns a coupling of `(μ, ν)` into a coupling of `(ν, μ)`. -/
theorem isCoupling_swap {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}
    (h : IsCoupling μ ν γ) :
    IsCoupling ν μ (γ.map Prod.swap) := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h.2
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h.1

/-- The diagonal pushforward of a measure `μ` is a coupling of `(μ, μ)`. -/
theorem isCoupling_diag (μ : Measure X) :
    IsCoupling μ μ (μ.map fun x => (x, x)) := by
  have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  constructor
  · rw [Measure.map_map measurable_fst hdiag]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hdiag]
    exact Measure.map_id

/-- Any coupling of a probability measure with another measure is a probability measure. -/
theorem IsCoupling.isProbabilityMeasure {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}
    [IsProbabilityMeasure μ] (h : IsCoupling μ ν γ) :
    IsProbabilityMeasure γ := by
  constructor
  have h1 : γ (Prod.fst ⁻¹' Set.univ) = (γ.map Prod.fst) Set.univ :=
    (Measure.map_apply measurable_fst MeasurableSet.univ).symm
  rw [Set.preimage_univ, h.1] at h1
  exact h1.trans measure_univ

end Couplings

/-! ## Wasserstein distances `W₁` and `W₂` -/

section WassersteinDefs

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- `1`-Wasserstein (Kantorovich–Rubinstein) distance `W₁(μ, ν)` valued in `ℝ≥0∞`. -/
def wasserstein1 (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × X)) (_ : IsCoupling μ ν γ), ∫⁻ p, edist p.1 p.2 ∂γ

/-- Squared `2`-Wasserstein distance `W₂²(μ, ν)` valued in `ℝ≥0∞`. -/
def wasserstein2Sq (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × X)) (_ : IsCoupling μ ν γ), ∫⁻ p, edist p.1 p.2 ^ (2 : ℕ) ∂γ

/-- `2`-Wasserstein distance `W₂(μ, ν) = (W₂²(μ, ν))^(1/2)` valued in `ℝ≥0∞`. -/
def wasserstein2 (μ ν : Measure X) : ℝ≥0∞ :=
  (wasserstein2Sq μ ν) ^ ((1 : ℝ) / 2)

/-- Upper bound on `wasserstein1` from any explicit coupling. -/
theorem wasserstein1_le_of_coupling {μ ν : Measure X} {γ : Measure (X × X)}
    (hγ : IsCoupling μ ν γ) :
    wasserstein1 μ ν ≤ ∫⁻ p, edist p.1 p.2 ∂γ :=
  iInf₂_le γ hγ

/-- Upper bound on `wasserstein2Sq` from any explicit coupling. -/
theorem wasserstein2Sq_le_of_coupling {μ ν : Measure X} {γ : Measure (X × X)}
    (hγ : IsCoupling μ ν γ) :
    wasserstein2Sq μ ν ≤ ∫⁻ p, edist p.1 p.2 ^ (2 : ℕ) ∂γ :=
  iInf₂_le γ hγ

/-- Reflexivity of `W₁`. -/
@[simp] theorem wasserstein1_self (μ : Measure X) : wasserstein1 μ μ = 0 := by
  refine le_antisymm ?_ bot_le
  have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  calc wasserstein1 μ μ
      ≤ ∫⁻ p, edist p.1 p.2 ∂(μ.map fun x => (x, x)) :=
        wasserstein1_le_of_coupling (isCoupling_diag μ)
    _ ≤ ∫⁻ x, edist x x ∂μ := lintegral_map_le _ hdiag.aemeasurable
    _ = 0 := by simp

/-- Symmetry of `W₁`. -/
theorem wasserstein1_comm (μ ν : Measure X) : wasserstein1 μ ν = wasserstein1 ν μ := by
  have hle : ∀ P Q : Measure X, wasserstein1 P Q ≤ wasserstein1 Q P := by
    intro P Q
    refine le_iInf₂ fun γ hγ => ?_
    calc wasserstein1 P Q
        ≤ ∫⁻ p, edist p.1 p.2 ∂(γ.map Prod.swap) :=
          wasserstein1_le_of_coupling (isCoupling_swap hγ)
      _ = ∫⁻ p, edist p.2 p.1 ∂γ :=
          lintegral_map_equiv (fun p : X × X => edist p.1 p.2) MeasurableEquiv.prodComm
      _ = ∫⁻ p, edist p.1 p.2 ∂γ := by simp_rw [edist_comm]
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Reflexivity of `W₂²`. -/
@[simp] theorem wasserstein2Sq_self (μ : Measure X) : wasserstein2Sq μ μ = 0 := by
  refine le_antisymm ?_ bot_le
  have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  calc wasserstein2Sq μ μ
      ≤ ∫⁻ p, edist p.1 p.2 ^ (2 : ℕ) ∂(μ.map fun x => (x, x)) :=
        wasserstein2Sq_le_of_coupling (isCoupling_diag μ)
    _ ≤ ∫⁻ x, edist x x ^ (2 : ℕ) ∂μ := lintegral_map_le _ hdiag.aemeasurable
    _ = 0 := by simp

/-- Reflexivity of `W₂`. -/
@[simp] theorem wasserstein2_self (μ : Measure X) : wasserstein2 μ μ = 0 := by
  simp [wasserstein2]

/-- Symmetry of `W₂²`. -/
theorem wasserstein2Sq_comm (μ ν : Measure X) : wasserstein2Sq μ ν = wasserstein2Sq ν μ := by
  have hle : ∀ P Q : Measure X, wasserstein2Sq P Q ≤ wasserstein2Sq Q P := by
    intro P Q
    refine le_iInf₂ fun γ hγ => ?_
    calc wasserstein2Sq P Q
        ≤ ∫⁻ p, edist p.1 p.2 ^ (2 : ℕ) ∂(γ.map Prod.swap) :=
          wasserstein2Sq_le_of_coupling (isCoupling_swap hγ)
      _ = ∫⁻ p, edist p.2 p.1 ^ (2 : ℕ) ∂γ :=
          lintegral_map_equiv (fun p : X × X => edist p.1 p.2 ^ (2 : ℕ)) MeasurableEquiv.prodComm
      _ = ∫⁻ p, edist p.1 p.2 ^ (2 : ℕ) ∂γ := by simp_rw [edist_comm]
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Symmetry of `W₂`. -/
theorem wasserstein2_comm (μ ν : Measure X) : wasserstein2 μ ν = wasserstein2 ν μ := by
  simp only [wasserstein2, wasserstein2Sq_comm]

/-! ## Maximal TV coupling and bounded-diameter bounds -/

omit [PseudoEMetricSpace X] in
/-- Existence of a maximal coupling achieving transport weight at most `tvDist μ ν` off the
diagonal, yielding explicit bounds for any bounded cost function. -/
private theorem exists_maximal_coupling_bound (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X × X → ℝ≥0∞) (hdiag0 : ∀ x, c (x, x) = 0)
    (C : ℝ≥0∞) (hC : ∀ p, c p ≤ C) :
    ∃ γ : Measure (X × X), IsCoupling μ ν γ ∧ ∫⁻ p, c p ∂γ ≤ C * tvDist μ ν := by
  by_cases htv : tvDist μ ν = 0
  · have hμν : μ = ν := (tvDist_eq_zero_iff μ ν).mp htv
    subst hμν
    refine ⟨μ.map fun x => (x, x), isCoupling_diag μ, ?_⟩
    have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
    calc ∫⁻ p, c p ∂(μ.map fun x => (x, x))
        ≤ ∫⁻ x, c (x, x) ∂μ := lintegral_map_le c hdiag.aemeasurable
      _ = 0 := by simp [hdiag0]
      _ ≤ C * tvDist μ μ := zero_le
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
    let m : Measure X := μ.restrict s + ν.restrict sᶜ
    have hm_le_μ : m ≤ μ := by
      calc μ.restrict s + ν.restrict sᶜ
          ≤ μ.restrict s + μ.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
        _ = μ := Measure.restrict_add_restrict_compl hs.measurableSet
    have hm_le_ν : m ≤ ν := by
      calc μ.restrict s + ν.restrict sᶜ
          ≤ ν.restrict s + ν.restrict sᶜ := add_le_add hs.le_on le_rfl
        _ = ν := Measure.restrict_add_restrict_compl hs.measurableSet
    have : IsFiniteMeasure m := isFiniteMeasure_of_le μ hm_le_μ
    let μ' : Measure X := μ - m
    let ν' : Measure X := ν - m
    have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ Measure.sub_le
    have : IsFiniteMeasure ν' := isFiniteMeasure_of_le ν Measure.sub_le
    have hμ_decomp : m + μ' = μ := by
      ext A hA
      rw [Measure.add_apply, Measure.sub_apply hA hm_le_μ, add_tsub_cancel_of_le (hm_le_μ A)]
    have hν_decomp : m + ν' = ν := by
      ext A hA
      rw [Measure.add_apply, Measure.sub_apply hA hm_le_ν, add_tsub_cancel_of_le (hm_le_ν A)]
    have ht_eq : μ' Set.univ = tvDist μ ν := by
      have h2 := two_mul_tvDist_eq_etvDist μ ν (by simp)
      rw [hs.etvDist_eq] at h2
      have hle_s : μ s ≤ ν s := by
        have h := hs.le_on s
        rwa [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet,
          Set.inter_self] at h
      have hge_sc : ν sᶜ ≤ μ sᶜ := by
        have h := hs.ge_on_compl sᶜ
        rwa [Measure.restrict_apply hs.measurableSet.compl,
          Measure.restrict_apply hs.measurableSet.compl, Set.inter_self] at h
      have hsub_eq : ν s - μ s = μ sᶜ - ν sᶜ := by
        have hμ1 : μ s + μ sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
        have hν1 : ν s + ν sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
        have hreal : (ν s).toReal - (μ s).toReal = (μ sᶜ).toReal - (ν sᶜ).toReal := by
          have hμr := congrArg ENNReal.toReal hμ1
          have hνr := congrArg ENNReal.toReal hν1
          rw [ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ), ENNReal.toReal_one] at hμr
          rw [ENNReal.toReal_add (measure_ne_top ν s) (measure_ne_top ν sᶜ), ENNReal.toReal_one] at hνr
          linarith
        rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ν s)),
          ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top μ sᶜ)),
          ENNReal.toReal_sub_of_le hle_s (measure_ne_top ν s),
          ENNReal.toReal_sub_of_le hge_sc (measure_ne_top μ sᶜ), hreal]
      rw [← hsub_eq, ← two_mul] at h2
      have htv_eq : tvDist μ ν = ν s - μ s :=
        (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h2
      rw [htv_eq, Measure.sub_apply MeasurableSet.univ hm_le_μ]
      simp only [m, Measure.add_apply, Measure.restrict_apply_univ, measure_univ]
      have hν1 : ν s + ν sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
      have hreal : (1 : ℝ) - ((μ s).toReal + (ν sᶜ).toReal) = (ν s).toReal - (μ s).toReal := by
        have hνr := congrArg ENNReal.toReal hν1
        rw [ENNReal.toReal_add (measure_ne_top ν s) (measure_ne_top ν sᶜ), ENNReal.toReal_one] at hνr
        linarith
      have hm_le1 : μ s + ν sᶜ ≤ 1 := by
        simpa [m, Measure.add_apply, Measure.restrict_apply_univ, measure_univ] using hm_le_μ Set.univ
      rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ν s)),
        ENNReal.toReal_sub_of_le hm_le1 ENNReal.one_ne_top,
        ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top ν sᶜ),
        ENNReal.toReal_one,
        ENNReal.toReal_sub_of_le hle_s (measure_ne_top ν s), hreal]
    have ht_eq' : ν' Set.univ = tvDist μ ν := by
      have hμ1 : m Set.univ + μ' Set.univ = 1 := by
        rw [← Measure.add_apply, hμ_decomp, measure_univ]
      have hν1 : m Set.univ + ν' Set.univ = 1 := by
        rw [← Measure.add_apply, hν_decomp, measure_univ]
      have hne : m Set.univ ≠ ⊤ := measure_ne_top m Set.univ
      have heq : μ' Set.univ = ν' Set.univ :=
        (ENNReal.add_right_inj hne).mp (hμ1.trans hν1.symm)
      rw [← heq, ht_eq]
    set t : ℝ≥0∞ := tvDist μ ν
    have ht_ne_top : t ≠ ⊤ := tvDist_ne_top μ ν
    let γ : Measure (X × X) := m.map (fun x => (x, x)) + t⁻¹ • (μ'.prod ν')
    have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
    have hγ_coup : IsCoupling μ ν γ := by
      constructor
      · simp only [γ, Measure.map_add _ _ measurable_fst]
        rw [Measure.map_map measurable_fst hdiag]
        have hid : (Prod.fst ∘ fun x : X => (x, x)) = id := rfl
        rw [hid, Measure.map_id]
        have hfst : (t⁻¹ • (μ'.prod ν')).map Prod.fst = t⁻¹ • (ν' Set.univ • μ') := by
          ext A hA
          rw [Measure.map_apply measurable_fst hA, Measure.smul_apply, Measure.smul_apply,
            Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set X) := by ext p; simp
          rw [hpre, Measure.prod_prod, mul_comm (μ' A)]
        rw [hfst, ht_eq', smul_smul, ENNReal.inv_mul_cancel htv ht_ne_top, one_smul, hμ_decomp]
      · simp only [γ, Measure.map_add _ _ measurable_snd]
        rw [Measure.map_map measurable_snd hdiag]
        have hid : (Prod.snd ∘ fun x : X => (x, x)) = id := rfl
        rw [hid, Measure.map_id]
        have hsnd : (t⁻¹ • (μ'.prod ν')).map Prod.snd = t⁻¹ • (μ' Set.univ • ν') := by
          ext A hA
          rw [Measure.map_apply measurable_snd hA, Measure.smul_apply, Measure.smul_apply,
            Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hpre : Prod.snd ⁻¹' A = (Set.univ : Set X) ×ˢ A := by ext p; simp
          rw [hpre, Measure.prod_prod]
        rw [hsnd, ht_eq, smul_smul, ENNReal.inv_mul_cancel htv ht_ne_top, one_smul, hν_decomp]
    refine ⟨γ, hγ_coup, ?_⟩
    simp only [γ, lintegral_add_measure, lintegral_smul_measure]
    have hterm1 : ∫⁻ p, c p ∂(m.map fun x => (x, x)) = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ p, c p ∂(m.map fun x => (x, x))
          ≤ ∫⁻ x, c (x, x) ∂m := lintegral_map_le c hdiag.aemeasurable
        _ = 0 := by simp [hdiag0]
    have hterm2 : t⁻¹ * ∫⁻ p, c p ∂(μ'.prod ν') ≤ C * t := by
      calc t⁻¹ * ∫⁻ p, c p ∂(μ'.prod ν')
          ≤ t⁻¹ * ∫⁻ _, C ∂(μ'.prod ν') := by gcongr; exact hC _
        _ = t⁻¹ * (C * (μ'.prod ν') Set.univ) := by rw [lintegral_const]
        _ = t⁻¹ * (C * (t * t)) := by
            rw [← Set.univ_prod_univ, Measure.prod_prod, ht_eq, ht_eq']
        _ = C * (t⁻¹ * t * t) := by ring
        _ = C * t := by rw [ENNReal.inv_mul_cancel htv ht_ne_top, one_mul]
    rw [hterm1, zero_add]
    exact hterm2

/-- **Bounded-diameter TV upper bound for `W₁`**: if `edist x y ≤ D` everywhere, then
`W₁(μ, ν) ≤ D * tvDist μ ν` for probability measures `μ, ν`. -/
theorem wasserstein1_le_diam_mul_tvDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) :
    wasserstein1 μ ν ≤ D * tvDist μ ν := by
  obtain ⟨γ, hγ, hbound⟩ :=
    exists_maximal_coupling_bound μ ν (fun p : X × X => edist p.1 p.2)
      (fun x => edist_self x) D (fun p => hD p.1 p.2)
  exact (wasserstein1_le_of_coupling hγ).trans hbound

/-- **Bounded-diameter TV upper bound for `W₂²`**: if `edist x y ≤ D` everywhere, then
`W₂²(μ, ν) ≤ D² * tvDist μ ν` for probability measures `μ, ν`. -/
theorem wasserstein2Sq_le_diam_sq_mul_tvDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) :
    wasserstein2Sq μ ν ≤ D ^ (2 : ℕ) * tvDist μ ν := by
  obtain ⟨γ, hγ, hbound⟩ :=
    exists_maximal_coupling_bound μ ν (fun p : X × X => edist p.1 p.2 ^ (2 : ℕ))
      (fun x => by simp) (D ^ (2 : ℕ))
      (fun p => pow_le_pow_left' (hD p.1 p.2) 2)
  exact (wasserstein2Sq_le_of_coupling hγ).trans hbound

/-- **Order comparison `W₁ ≤ W₂`** for probability measures when `edist` is measurable on
`X × X` (proved via the elementary quadratic Cauchy–Schwarz inequality). -/
theorem wasserstein1_le_wasserstein2 (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmeas : Measurable (fun p : X × X => edist p.1 p.2)) :
    wasserstein1 μ ν ≤ wasserstein2 μ ν := by
  unfold wasserstein2
  have hsq : wasserstein1 μ ν ^ (2 : ℕ) ≤ wasserstein2Sq μ ν := by
    refine le_iInf₂ fun γ hγ => ?_
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    set I₁ : ℝ≥0∞ := ∫⁻ p, edist p.1 p.2 ∂γ
    set I₂ : ℝ≥0∞ := ∫⁻ p, edist p.1 p.2 ^ (2 : ℕ) ∂γ
    have hI : I₁ ^ (2 : ℕ) ≤ I₂ := by
      by_cases hI₂ : I₂ = ⊤
      · rw [hI₂]; exact le_top
      have hquad : ∀ t : ℝ≥0∞, t ≠ ⊤ → 2 * t * I₁ ≤ t ^ (2 : ℕ) * I₂ + 1 := by
        intro t ht
        have hpt : ∀ p : X × X,
            2 * t * edist p.1 p.2 ≤ t ^ (2 : ℕ) * edist p.1 p.2 ^ (2 : ℕ) + 1 := by
          intro p
          by_cases he : edist p.1 p.2 = ⊤
          · by_cases ht0 : t = 0
            · simp [ht0]
            · rw [he, ENNReal.top_pow (by norm_num), ENNReal.mul_top (pow_ne_zero 2 ht0),
                top_add]
              exact le_top
          · have hreal : 2 * t.toReal * (edist p.1 p.2).toReal ≤
                t.toReal ^ 2 * (edist p.1 p.2).toReal ^ 2 + 1 := by
              nlinarith [sq_nonneg (t.toReal * (edist p.1 p.2).toReal - 1)]
            have hof := ENNReal.ofReal_le_ofReal hreal
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal ht, ENNReal.ofReal_toReal he,
              ENNReal.ofReal_add (by positivity) zero_le_one,
              ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal ht, ENNReal.ofReal_toReal he, ENNReal.ofReal_one] at hof
            exact hof
        calc 2 * t * I₁
            = ∫⁻ p, 2 * t * edist p.1 p.2 ∂γ := (lintegral_const_mul _ hmeas).symm
          _ ≤ ∫⁻ p, (t ^ (2 : ℕ) * edist p.1 p.2 ^ (2 : ℕ) + 1) ∂γ := lintegral_mono hpt
          _ = ∫⁻ p, t ^ (2 : ℕ) * edist p.1 p.2 ^ (2 : ℕ) ∂γ + ∫⁻ _, (1 : ℝ≥0∞) ∂γ :=
              lintegral_add_right _ measurable_const
          _ = t ^ (2 : ℕ) * I₂ + 1 := by
              rw [lintegral_const_mul _ (hmeas.pow_const 2), lintegral_const, measure_univ, mul_one]
      have hI₁_ne_top : I₁ ≠ ⊤ := by
        have h1 := hquad 1 ENNReal.one_ne_top
        simp only [mul_one, one_pow, one_mul] at h1
        intro htop
        rw [htop, ENNReal.mul_top two_ne_zero] at h1
        exact ENNReal.add_ne_top.mpr ⟨hI₂, ENNReal.one_ne_top⟩ (top_le_iff.mp h1)
      have hreal_quad : ∀ t : ℝ, 0 ≤ t → 2 * t * I₁.toReal ≤ t ^ 2 * I₂.toReal + 1 := by
        intro t ht
        have hq := hquad (ENNReal.ofReal t) ENNReal.ofReal_ne_top
        have hrt := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hI₂,
            ENNReal.one_ne_top⟩) hq
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ENNReal.toReal_ofReal ht,
          ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hI₂)
            ENNReal.one_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht, ENNReal.toReal_one] at hrt
        exact hrt
      have hreal_sq : I₁.toReal ^ 2 ≤ I₂.toReal := by
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := I₂)) with h0 | hpos
        · have hI₁0 : I₁.toReal = 0 := by
            by_contra hne
            have hI₁pos : 0 < I₁.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
            have hcontra := hreal_quad (1 / I₁.toReal) (by positivity)
            rw [← h0, mul_zero, zero_add] at hcontra
            have hval : 2 * (1 / I₁.toReal) * I₁.toReal = 2 := by field_simp
            linarith
          rw [hI₁0, ← h0]
          norm_num
        · have hspec := hreal_quad (I₁.toReal / I₂.toReal) (div_nonneg ENNReal.toReal_nonneg (le_of_lt hpos))
          have h1 : 2 * (I₁.toReal / I₂.toReal) * I₁.toReal = 2 * (I₁.toReal ^ 2 / I₂.toReal) := by
            ring
          have h2 : (I₁.toReal / I₂.toReal) ^ 2 * I₂.toReal = I₁.toReal ^ 2 / I₂.toReal := by
            field_simp
          have h3 : I₁.toReal ^ 2 / I₂.toReal ≤ 1 := by linarith
          have h4 := (div_le_iff₀ hpos).mp h3
          linarith
      rw [← ENNReal.ofReal_toReal hI₁_ne_top, ← ENNReal.ofReal_toReal hI₂,
        ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal_sq
    exact (pow_le_pow_left' (wasserstein1_le_of_coupling hγ) 2).trans hI
  calc wasserstein1 μ ν
      = (wasserstein1 μ ν ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ (wasserstein2Sq μ ν) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)

end WassersteinDefs

/-! ## Kantorovich–Rubinstein duality direction -/

section KantorovichRubinstein

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Kantorovich–Rubinstein duality (upper bound direction)**: for any measurable `L`-Lipschitz
function `f : X → ℝ` integrable under probability measures `μ` and `ν`,
`ENNReal.ofReal |∫ f dμ - ∫ f dν| ≤ L * W₁(μ, ν)`. -/
theorem abs_integral_sub_le_lipschitz_mul_wasserstein1 (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {f : X → ℝ} (hf_meas : Measurable f) (hf_lip : LipschitzWith L f)
    (hintμ : Integrable f μ) (hintν : Integrable f ν) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (L : ℝ≥0∞) * wasserstein1 μ ν := by
  by_cases hL : L = 0
  · subst hL
    have hconst : ∀ x y : X, f x = f y := fun x y => by
      have h := hf_lip x y
      simpa using h
    have hne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set X)]
      exact absurd (measure_univ (μ := μ)) (by rw [h0]; exact zero_ne_one)
    obtain ⟨x₀⟩ := hne
    have hfeq : f = fun _ => f x₀ := funext fun x => hconst x x₀
    rw [hfeq, integral_const, integral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
      measure_univ, measure_univ, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hL0 : (L : ℝ≥0∞) ≠ 0 := by simpa using hL
    rw [wasserstein1, ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun γ => ?_
    rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun hγ => ?_
    have hint₁ : Integrable (fun p : X × X => f p.1) γ := by
      have h : Integrable f (γ.map Prod.fst) := hγ.1.symm ▸ hintμ
      exact (integrable_map_measure hf_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp h
    have hint₂ : Integrable (fun p : X × X => f p.2) γ := by
      have h : Integrable f (γ.map Prod.snd) := hγ.2.symm ▸ hintν
      exact (integrable_map_measure hf_meas.aestronglyMeasurable measurable_snd.aemeasurable).mp h
    have hμ_eq : ∫ x, f x ∂μ = ∫ p, f p.1 ∂γ := by
      rw [← hγ.1, integral_map measurable_fst.aemeasurable hf_meas.aestronglyMeasurable]
    have hν_eq : ∫ x, f x ∂ν = ∫ p, f p.2 ∂γ := by
      rw [← hγ.2, integral_map measurable_snd.aemeasurable hf_meas.aestronglyMeasurable]
    have hdiff : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ∫ p, |f p.1 - f p.2| ∂γ := by
      rw [hμ_eq, hν_eq, ← integral_sub hint₁ hint₂]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p : X × X => f p.1 - f p.2)
    have hsub_int : Integrable (fun p : X × X => |f p.1 - f p.2|) γ := (hint₁.sub hint₂).abs
    calc ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν|
        ≤ ENNReal.ofReal (∫ p, |f p.1 - f p.2| ∂γ) := ENNReal.ofReal_le_ofReal hdiff
      _ = ∫⁻ p, ENNReal.ofReal |f p.1 - f p.2| ∂γ :=
          ofReal_integral_eq_lintegral_ofReal hsub_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      _ = ∫⁻ p, edist (f p.1) (f p.2) ∂γ := by
          congr 1 with p
          rw [edist_dist, Real.dist_eq]
      _ ≤ ∫⁻ p, (L : ℝ≥0∞) * edist p.1 p.2 ∂γ := lintegral_mono fun p => hf_lip p.1 p.2
      _ = (L : ℝ≥0∞) * ∫⁻ p, edist p.1 p.2 ∂γ := lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top

/-- **Bounded-Lipschitz Kantorovich–Rubinstein corollary** on a Borel pseudometric space:
measurability and integrability follow automatically from boundedness and Lipschitz continuity. -/
theorem abs_integral_sub_le_lipschitz_mul_wasserstein1_of_bounded [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {M : ℝ} {f : X → ℝ} (hf_lip : LipschitzWith L f) (hf_bdd : ∀ x, |f x| ≤ M) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (L : ℝ≥0∞) * wasserstein1 μ ν := by
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have hintμ : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf_bdd x)
  have hintν : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf_bdd x)
  exact abs_integral_sub_le_lipschitz_mul_wasserstein1 μ ν hf_meas hf_lip hintμ hintν

/-- Real-valued Kantorovich–Rubinstein bound when `W₁(μ, ν) < ⊤`. -/
theorem abs_integral_sub_le_lipschitz_mul_wasserstein1_toReal (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {f : X → ℝ} (hf_meas : Measurable f) (hf_lip : LipschitzWith L f)
    (hintμ : Integrable f μ) (hintν : Integrable f ν) (hw : wasserstein1 μ ν ≠ ⊤) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (L : ℝ) * (wasserstein1 μ ν).toReal := by
  have h := abs_integral_sub_le_lipschitz_mul_wasserstein1 μ ν hf_meas hf_lip hintμ hintν
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hw) h
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  exact hreal

end KantorovichRubinstein

end OpenTheory.Probability

/-! ## Wasserstein-1 pushforward stability and generator approximation bounds -/

namespace OpenTheory.Foundations.Probability

open OpenTheory.Probability

section WassersteinPushforward

/-- **Lipschitz Pushforward Stability for `W₁`:** pushing two probability measures through a
measurable `L`-Lipschitz map `g : Z → X` scales their `1`-Wasserstein distance by at most `L`:
`W₁(μ.map g, ν.map g) ≤ L * W₁(μ, ν)`. -/
theorem wasserstein1_pushforward_lipschitz_le {Z X : Type*}
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {g : Z → X} (hg_meas : Measurable g) (hg_lip : LipschitzWith L g) :
    wasserstein1 (μ.map g) (ν.map g) ≤ (L : ℝ≥0∞) * wasserstein1 μ ν := by
  have hmap_coup : ∀ {γ : Measure (Z × Z)}, IsCoupling μ ν γ →
      IsCoupling (μ.map g) (ν.map g) (γ.map (Prod.map g g)) := by
    intro γ hγ
    have hgg : Measurable (Prod.map g g) := hg_meas.prodMap hg_meas
    constructor
    · rw [Measure.map_map measurable_fst hgg]
      have hc : (Prod.fst ∘ Prod.map g g : Z × Z → X) = g ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map hg_meas measurable_fst, hγ.1]
    · rw [Measure.map_map measurable_snd hgg]
      have hc : (Prod.snd ∘ Prod.map g g : Z × Z → X) = g ∘ Prod.snd := rfl
      rw [hc, ← Measure.map_map hg_meas measurable_snd, hγ.2]
  by_cases hL : L = 0
  · subst hL
    have hprod : IsCoupling μ ν (μ.prod ν) := isCoupling_prod μ ν
    have hgg : Measurable (Prod.map g g) := hg_meas.prodMap hg_meas
    have hzero : wasserstein1 (μ.map g) (ν.map g) ≤ 0 := by
      calc wasserstein1 (μ.map g) (ν.map g)
          ≤ ∫⁻ p, edist p.1 p.2 ∂((μ.prod ν).map (Prod.map g g)) :=
            wasserstein1_le_of_coupling (hmap_coup hprod)
        _ ≤ ∫⁻ q, edist (g q.1) (g q.2) ∂(μ.prod ν) :=
            lintegral_map_le (fun p : X × X => edist p.1 p.2) hgg.aemeasurable
        _ ≤ ∫⁻ q, ((0 : ℝ≥0) : ℝ≥0∞) * edist q.1 q.2 ∂(μ.prod ν) :=
            lintegral_mono fun q => hg_lip q.1 q.2
        _ = 0 := by simp
    exact hzero.trans zero_le
  · have hL0 : (L : ℝ≥0∞) ≠ 0 := by simpa using hL
    conv_rhs => rw [wasserstein1, ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun γ => ?_
    rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top]
    refine le_iInf fun hγ => ?_
    have hgg : Measurable (Prod.map g g) := hg_meas.prodMap hg_meas
    calc wasserstein1 (μ.map g) (ν.map g)
        ≤ ∫⁻ p, edist p.1 p.2 ∂(γ.map (Prod.map g g)) :=
          wasserstein1_le_of_coupling (hmap_coup hγ)
      _ ≤ ∫⁻ q, edist (g q.1) (g q.2) ∂γ :=
          lintegral_map_le (fun p : X × X => edist p.1 p.2) hgg.aemeasurable
      _ ≤ ∫⁻ q, (L : ℝ≥0∞) * edist q.1 q.2 ∂γ :=
          lintegral_mono fun q => hg_lip q.1 q.2
      _ = (L : ℝ≥0∞) * ∫⁻ q, edist q.1 q.2 ∂γ :=
          lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top

/-- **Synchronous-Coupling `L¹` Pushforward Approximation Bound:**
for any two measurable maps `f, g : Z → X` acting on a shared law `μ`,
`W₁(μ.map f, μ.map g) ≤ ∫⁻ z, edist (f z) (g z) ∂μ`. -/
theorem wasserstein1_map_le_lintegral_edist {Z X : Type*}
    [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure Z) {f g : Z → X} (hf : Measurable f) (hg : Measurable g) :
    wasserstein1 (μ.map f) (μ.map g) ≤ ∫⁻ z, edist (f z) (g z) ∂μ := by
  have hfg : Measurable (fun z : Z => (f z, g z)) := hf.prodMk hg
  have hcoup : IsCoupling (μ.map f) (μ.map g) (μ.map fun z => (f z, g z)) := by
    constructor
    · rw [Measure.map_map measurable_fst hfg]
      rfl
    · rw [Measure.map_map measurable_snd hfg]
      rfl
  calc wasserstein1 (μ.map f) (μ.map g)
      ≤ ∫⁻ p, edist p.1 p.2 ∂(μ.map fun z => (f z, g z)) :=
        wasserstein1_le_of_coupling hcoup
    _ ≤ ∫⁻ z, edist (f z) (g z) ∂μ :=
        lintegral_map_le (fun p : X × X => edist p.1 p.2) hfg.aemeasurable

/-- **Pointwise `δ`-Accurate Pushforward `W₁` Bound:**
if `edist (f z) (g z) ≤ δ` everywhere on `Z`, then `W₁(μ.map f, μ.map g) ≤ δ`. -/
theorem wasserstein1_map_le_of_pointwise_edist {Z X : Type*}
    [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {f g : Z → X} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ≥0∞} (hδ : ∀ z : Z, edist (f z) (g z) ≤ δ) :
    wasserstein1 (μ.map f) (μ.map g) ≤ δ := by
  calc wasserstein1 (μ.map f) (μ.map g)
      ≤ ∫⁻ z, edist (f z) (g z) ∂μ := wasserstein1_map_le_lintegral_edist μ hf hg
    _ ≤ ∫⁻ _, δ ∂μ := lintegral_mono hδ
    _ = δ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Combined Prior-Shift & Decoder-Approximation `W₁` Bound:**
if `g₁` is `L`-Lipschitz and `g₂` approximates `g₁` within `δ` pointwise, then for any latent
probability laws `μ, ν` on `Z`, `W₁(μ.map g₁, ν.map g₂) ≤ L * W₁(μ, ν) + δ` (without requiring
`StandardBorelSpace` gluing). -/
theorem wasserstein1_decoder_error_and_prior_shift {Z X : Type*}
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ≥0} {g₁ g₂ : Z → X} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hlip : LipschitzWith L g₁) {δ : ℝ≥0∞} (hδ : ∀ z : Z, edist (g₁ z) (g₂ z) ≤ δ) :
    wasserstein1 (μ.map g₁) (ν.map g₂) ≤ (L : ℝ≥0∞) * wasserstein1 μ ν + δ := by
  have hmap_coup : ∀ {γ : Measure (Z × Z)}, IsCoupling μ ν γ →
      IsCoupling (μ.map g₁) (ν.map g₂) (γ.map (Prod.map g₁ g₂)) := by
    intro γ hγ
    have h12 : Measurable (Prod.map g₁ g₂) := hg₁.prodMap hg₂
    constructor
    · rw [Measure.map_map measurable_fst h12]
      have hc : (Prod.fst ∘ Prod.map g₁ g₂ : Z × Z → X) = g₁ ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map hg₁ measurable_fst, hγ.1]
    · rw [Measure.map_map measurable_snd h12]
      have hc : (Prod.snd ∘ Prod.map g₁ g₂ : Z × Z → X) = g₂ ∘ Prod.snd := rfl
      rw [hc, ← Measure.map_map hg₂ measurable_snd, hγ.2]
  have hpt : ∀ q : Z × Z, edist (g₁ q.1) (g₂ q.2) ≤ (L : ℝ≥0∞) * edist q.1 q.2 + δ := fun q =>
    (edist_triangle (g₁ q.1) (g₁ q.2) (g₂ q.2)).trans (add_le_add (hlip q.1 q.2) (hδ q.2))
  have hstep : ∀ (γ : Measure (Z × Z)), IsCoupling μ ν γ →
      wasserstein1 (μ.map g₁) (ν.map g₂) ≤ (L : ℝ≥0∞) * (∫⁻ q, edist q.1 q.2 ∂γ) + δ := by
    intro γ hγ
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have h12 : Measurable (Prod.map g₁ g₂) := hg₁.prodMap hg₂
    calc wasserstein1 (μ.map g₁) (ν.map g₂)
        ≤ ∫⁻ p, edist p.1 p.2 ∂(γ.map (Prod.map g₁ g₂)) :=
          wasserstein1_le_of_coupling (hmap_coup hγ)
      _ ≤ ∫⁻ q, edist (g₁ q.1) (g₂ q.2) ∂γ :=
          lintegral_map_le (fun p : X × X => edist p.1 p.2) h12.aemeasurable
      _ ≤ ∫⁻ q, ((L : ℝ≥0∞) * edist q.1 q.2 + δ) ∂γ :=
          lintegral_mono hpt
      _ = (∫⁻ q, (L : ℝ≥0∞) * edist q.1 q.2 ∂γ) + ∫⁻ _, δ ∂γ :=
          lintegral_add_right _ measurable_const
      _ = (L : ℝ≥0∞) * (∫⁻ q, edist q.1 q.2 ∂γ) + δ := by
          rw [lintegral_const_mul' (L : ℝ≥0∞) _ ENNReal.coe_ne_top, lintegral_const,
            measure_univ, mul_one]
  by_cases hL : L = 0
  · subst hL
    have h := hstep (μ.prod ν) (isCoupling_prod μ ν)
    simp only [ENNReal.coe_zero, zero_mul, zero_add] at h ⊢
    exact h
  · have hL0 : (L : ℝ≥0∞) ≠ 0 := by simpa using hL
    conv_rhs => rw [wasserstein1, ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top, ENNReal.iInf_add]
    refine le_iInf fun γ => ?_
    rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.coe_ne_top, ENNReal.iInf_add]
    exact le_iInf fun hγ => hstep γ hγ

end WassersteinPushforward

end OpenTheory.Foundations.Probability
