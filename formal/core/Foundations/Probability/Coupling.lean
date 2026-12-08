import Foundations.Probability.TotalVariation
import Foundations.Probability.Wasserstein
import StatLean.StatisticalLearning.Core.SampleLaw
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Couplings, coordinate-swap invariance, and hybrid telescoping

Pure Layer 1 probability infrastructure for general measurable spaces (zero `Fintype` or
diagonal-measurability requirements):

* **Coordinate-swap invariance:** `swapCoordMeasEquiv`, `swapCoordMeasEquiv_apply`, and
  `measurePreserving_swapCoordMeasEquiv` showing `(S, z') ↦ (Function.update S i z', S i)`
  preserves `(sampleLaw P n).prod P` for any measurable space `Z` and probability measure `P`;
* **Product-coupling dataset projections & hybrids:** `projDataset₁`, `projDataset₂`,
  `hybridDataset`, their measurability/boundary identities, and
  `measurePreserving_productCoupling_marginals`;
* **General-space Hahn maximal TV coupling:** `exists_maximal_tv_coupling_decomp` constructing an
  explicit coupling `γ = m.map diag + γ_off` with `∫ |g| ∂γ ≤ C * (tvDist ρ ρ').toReal` for any
  measurable bounded `g : Z × Z → ℝ` vanishing on the diagonal;
* **Coordinate-splitting Fubini identity:** `integral_pi_split_coord` on product probability
  measures `Measure.pi (fun _ : Fin (m + 1) => γ)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal

namespace OpenTheory.Foundations.Probability.Coupling

open OpenTheory.Probability

/-! ## Coordinate-exchange invariance on `(sampleLaw P n).prod P` -/

section CoordinateSwap

/-- Coordinate-exchange measurable equivalence `(S, z') ↦ (Function.update S i z', S i)` on
`(Fin n → Z) × Z` for an arbitrary measurable space `Z`. -/
def swapCoordMeasEquiv {n : ℕ} {Z : Type*} [MeasurableSpace Z] (i : Fin n) :
    ((Fin n → Z) × Z) ≃ᵐ ((Fin n → Z) × Z) :=
  ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) => Z)
      (Equiv.swap (some i) none))).trans
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z))

/-- Explicit evaluation formula for `swapCoordMeasEquiv i`. -/
theorem swapCoordMeasEquiv_apply {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (i : Fin n) (S : Fin n → Z) (z' : Z) :
    swapCoordMeasEquiv i (S, z') = (Function.update S i z', S i) := by
  have hfwd : ∀ (f : Option (Fin n) → Z),
      MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z) f =
        (fun j : Fin n => f (some j), f none) := by
    intro f
    rfl
  have hsymm_some : ∀ (j : Fin n),
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).symm (S, z') (some j) = S j := by
    intro j
    have := congrArg (fun p => p.1 j)
      ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).apply_symm_apply (S, z'))
    simpa [hfwd] using this
  have hsymm_none :
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).symm (S, z') none = z' := by
    have := congrArg Prod.snd
      ((MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)).apply_symm_apply (S, z'))
    simpa [hfwd] using this
  have hpi : ∀ (f : Option (Fin n) → Z) (x : Option (Fin n)),
      Equiv.piCongrLeft (fun _ : Option (Fin n) => Z) (Equiv.swap (some i) none) f x =
        f ((Equiv.swap (some i) none) x) := by
    intro f x
    have := Equiv.piCongrLeft_apply_apply (fun _ : Option (Fin n) => Z)
      (Equiv.swap (some i) none) f ((Equiv.swap (some i) none) x)
    simpa [Equiv.swap_apply_self] using this
  unfold swapCoordMeasEquiv
  simp only [MeasurableEquiv.trans_apply, hfwd, MeasurableEquiv.coe_piCongrLeft]
  apply Prod.ext
  · funext j
    dsimp only
    rw [hpi]
    by_cases hj : j = i
    · subst hj
      rw [Equiv.swap_apply_left, hsymm_none, Function.update_self]
    · have hne : (some j : Option (Fin n)) ≠ some i := (Option.some_injective _).ne hj
      have hne' : (some j : Option (Fin n)) ≠ none := Option.some_ne_none j
      rw [Equiv.swap_apply_of_ne_of_ne hne hne', hsymm_some, Function.update_of_ne hj]
  · dsimp only
    rw [hpi, Equiv.swap_apply_right, hsymm_some]

/-- `swapCoordMeasEquiv i` preserves the product measure `(sampleLaw P n).prod P` on any
measurable space `Z` and any probability measure `P`. -/
theorem measurePreserving_swapCoordMeasEquiv {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (i : Fin n) :
    MeasurePreserving (swapCoordMeasEquiv i)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P) := by
  let eOpt : (Option (Fin n) → Z) ≃ᵐ ((Fin n → Z) × Z) :=
    MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => Z)
  have hsymm_mp : MeasurePreserving eOpt.symm
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P)
      (Measure.pi fun _ : Option (Fin n) => P) := by
    refine ⟨eOpt.symm.measurable, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin n) => P)
  have hfwd_mp : MeasurePreserving eOpt
      (Measure.pi fun _ : Option (Fin n) => P)
      ((StatLean.StatisticalLearning.sampleLaw P n).prod P) :=
    hsymm_mp.symm eOpt.symm
  have hswap_mp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Option (Fin n) => Z) (Equiv.swap (some i) none))
      (Measure.pi fun _ : Option (Fin n) => P)
      (Measure.pi fun _ : Option (Fin n) => P) :=
    measurePreserving_piCongrLeft (fun _ : Option (Fin n) => P) (Equiv.swap (some i) none)
  exact hfwd_mp.comp (hswap_mp.comp hsymm_mp)

end CoordinateSwap

/-! ## Product couplings, hybrid datasets, and Hahn maximal TV coupling -/

section MaximalCoupling

/-- First coordinate projection from a coupled `n`-sample `Fin n → Z × Z` to `Fin n → Z`. -/
def projDataset₁ {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) : Fin n → Z := fun i => (f i).1

/-- Second coordinate projection from a coupled `n`-sample `Fin n → Z × Z` to `Fin n → Z`. -/
def projDataset₂ {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) : Fin n → Z := fun i => (f i).2

/-- Hybrid dataset interpolating from `projDataset₁ f` (at `k = 0`) to `projDataset₂ f`
(at `k = n`), replacing one coupled coordinate at each step. -/
def hybridDataset {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) (k : ℕ) : Fin n → Z :=
  fun i => if i.val < k then (f i).2 else (f i).1

theorem measurable_projDataset₁ {n : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (projDataset₁ (n := n) (Z := Z)) :=
  Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)

theorem measurable_projDataset₂ {n : ℕ} {Z : Type*} [MeasurableSpace Z] :
    Measurable (projDataset₂ (n := n) (Z := Z)) :=
  Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)

theorem measurable_hybridDataset {n : ℕ} {Z : Type*} [MeasurableSpace Z] (k : ℕ) :
    Measurable (fun f : Fin n → Z × Z => hybridDataset f k) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i.val < k
  · simp only [hybridDataset, hi, ↓reduceIte]
    exact measurable_snd.comp (measurable_pi_apply i)
  · simp only [hybridDataset, hi, ↓reduceIte]
    exact measurable_fst.comp (measurable_pi_apply i)

theorem hybridDataset_zero {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) :
    hybridDataset f 0 = projDataset₁ f := by
  funext i; simp [hybridDataset, projDataset₁]

theorem hybridDataset_n {n : ℕ} {Z : Type*} (f : Fin n → Z × Z) :
    hybridDataset f n = projDataset₂ f := by
  funext i; simp [hybridDataset, projDataset₂, i.isLt]

theorem hybridDataset_succ_eq_update {n : ℕ} {Z : Type*}
    (f : Fin n → Z × Z) (k : Fin n) :
    hybridDataset f (k.val + 1) = Function.update (hybridDataset f k.val) k (f k).2 := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [hybridDataset]
  · rw [Function.update_of_ne hj]
    have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
    simp only [hybridDataset]
    by_cases hlt : j.val < k.val
    · have hlt' : j.val < k.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hlt' : ¬ j.val < k.val + 1 := by omega
      simp [hlt, hlt']

theorem hybridDataset_self_eq_fst {n : ℕ} {Z : Type*}
    (f : Fin n → Z × Z) (k : Fin n) :
    hybridDataset f k.val k = (f k).1 := by
  simp [hybridDataset]

/-- The first and second dataset projections of the `n`-fold product coupling
`Measure.pi (fun _ => γ)` have exact marginals `sampleLaw ρ n` and `sampleLaw ρ' n`. -/
theorem measurePreserving_productCoupling_marginals {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ρ ρ' : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    {γ : Measure (Z × Z)} (hγ : IsCoupling ρ ρ' γ) :
    MeasurePreserving (projDataset₁ (n := n) (Z := Z))
        (Measure.pi fun _ : Fin n => γ) (StatLean.StatisticalLearning.sampleLaw ρ n) ∧
    MeasurePreserving (projDataset₂ (n := n) (Z := Z))
        (Measure.pi fun _ : Fin n => γ) (StatLean.StatisticalLearning.sampleLaw ρ' n) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : MeasurePreserving Prod.fst γ ρ := ⟨measurable_fst, hγ.1⟩
  have h2 : MeasurePreserving Prod.snd γ ρ' := ⟨measurable_snd, hγ.2⟩
  exact ⟨measurePreserving_pi (fun _ : Fin n => γ) (fun _ : Fin n => ρ) (fun _ => h1),
    measurePreserving_pi (fun _ : Fin n => γ) (fun _ : Fin n => ρ') (fun _ => h2)⟩

/-- **General-Space Hahn Maximal Coupling Decomposition:**
For any measurable space `Z` and any probability measures `ρ, ρ' : Measure Z`, there exists an
explicit coupling `γ = m.map diag + γ_off` such that:
1. `IsCoupling ρ ρ' γ`, and
2. For every measurable function `g : Z × Z → ℝ` vanishing on the diagonal (`∀ z, g (z, z) = 0`)
   and bounded by `|g p| ≤ C` (`0 ≤ C`), `∫ p, |g p| ∂γ ≤ C * (tvDist ρ ρ').toReal`.
Requires neither `[Fintype Z]` nor measurability of the diagonal. -/
theorem exists_maximal_tv_coupling_decomp {Z : Type*} [MeasurableSpace Z]
    (ρ ρ' : Measure Z) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    ∃ γ : Measure (Z × Z),
      IsCoupling ρ ρ' γ ∧
      ∀ (g : Z × Z → ℝ) (C : ℝ), 0 ≤ C → Measurable g →
        (∀ z : Z, g (z, z) = 0) → (∀ p : Z × Z, |g p| ≤ C) →
        ∫ p, |g p| ∂γ ≤ C * (Probability.tvDist ρ ρ').toReal := by
  by_cases htv : Probability.tvDist ρ ρ' = 0
  · have hρ : ρ = ρ' := (tvDist_eq_zero_iff ρ ρ').mp htv
    subst hρ
    refine ⟨ρ.map (fun z => (z, z)), isCoupling_diag ρ, ?_⟩
    intro g C _ hmeas hdiag _
    have hdiag_meas : Measurable (fun z : Z => (z, z)) := measurable_id.prodMk measurable_id
    rw [integral_map hdiag_meas.aemeasurable
      (f := fun p : Z × Z => |g p|) (continuous_abs.measurable.comp hmeas).aestronglyMeasurable]
    simp [hdiag]
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition ρ ρ'
    let m : Measure Z := ρ.restrict s + ρ'.restrict sᶜ
    have hm_le_ρ : m ≤ ρ := by
      calc ρ.restrict s + ρ'.restrict sᶜ
          ≤ ρ.restrict s + ρ.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
        _ = ρ := Measure.restrict_add_restrict_compl hs.measurableSet
    have hm_le_ρ' : m ≤ ρ' := by
      calc ρ.restrict s + ρ'.restrict sᶜ
          ≤ ρ'.restrict s + ρ'.restrict sᶜ := add_le_add hs.le_on le_rfl
        _ = ρ' := Measure.restrict_add_restrict_compl hs.measurableSet
    have : IsFiniteMeasure m := isFiniteMeasure_of_le ρ hm_le_ρ
    let μ' : Measure Z := ρ - m
    let ν' : Measure Z := ρ' - m
    have : IsFiniteMeasure μ' := isFiniteMeasure_of_le ρ Measure.sub_le
    have : IsFiniteMeasure ν' := isFiniteMeasure_of_le ρ' Measure.sub_le
    have hρ_decomp : m + μ' = ρ := by
      ext A hA
      rw [Measure.add_apply, Measure.sub_apply hA hm_le_ρ, add_tsub_cancel_of_le (hm_le_ρ A)]
    have hρ'_decomp : m + ν' = ρ' := by
      ext A hA
      rw [Measure.add_apply, Measure.sub_apply hA hm_le_ρ', add_tsub_cancel_of_le (hm_le_ρ' A)]
    have ht_eq : μ' Set.univ = Probability.tvDist ρ ρ' := by
      have h2 := two_mul_tvDist_eq_etvDist ρ ρ' (by simp)
      rw [hs.etvDist_eq] at h2
      have hle_s : ρ s ≤ ρ' s := by
        have h := hs.le_on s
        rwa [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet,
          Set.inter_self] at h
      have hge_sc : ρ' sᶜ ≤ ρ sᶜ := by
        have h := hs.ge_on_compl sᶜ
        rwa [Measure.restrict_apply hs.measurableSet.compl,
          Measure.restrict_apply hs.measurableSet.compl, Set.inter_self] at h
      have hsub_eq : ρ' s - ρ s = ρ sᶜ - ρ' sᶜ := by
        have h1 : ρ s + ρ sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
        have h2' : ρ' s + ρ' sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
        have hreal : (ρ' s).toReal - (ρ s).toReal = (ρ sᶜ).toReal - (ρ' sᶜ).toReal := by
          have hr1 := congrArg ENNReal.toReal h1
          have hr2 := congrArg ENNReal.toReal h2'
          rw [ENNReal.toReal_add (measure_ne_top ρ s) (measure_ne_top ρ sᶜ), ENNReal.toReal_one] at hr1
          rw [ENNReal.toReal_add (measure_ne_top ρ' s) (measure_ne_top ρ' sᶜ), ENNReal.toReal_one] at hr2
          linarith
        rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ρ' s)),
          ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ρ sᶜ)),
          ENNReal.toReal_sub_of_le hle_s (measure_ne_top ρ' s),
          ENNReal.toReal_sub_of_le hge_sc (measure_ne_top ρ sᶜ), hreal]
      rw [← hsub_eq, ← two_mul] at h2
      have htv_eq : Probability.tvDist ρ ρ' = ρ' s - ρ s :=
        (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp h2
      rw [htv_eq, Measure.sub_apply MeasurableSet.univ hm_le_ρ]
      simp only [m, Measure.add_apply, Measure.restrict_apply_univ, measure_univ]
      have hρ'1 : ρ' s + ρ' sᶜ = 1 := by rw [measure_add_measure_compl hs.measurableSet, measure_univ]
      have hreal : (1 : ℝ) - ((ρ s).toReal + (ρ' sᶜ).toReal) = (ρ' s).toReal - (ρ s).toReal := by
        have hr := congrArg ENNReal.toReal hρ'1
        rw [ENNReal.toReal_add (measure_ne_top ρ' s) (measure_ne_top ρ' sᶜ), ENNReal.toReal_one] at hr
        linarith
      have hm_le1 : ρ s + ρ' sᶜ ≤ 1 := by
        simpa [m, Measure.add_apply, Measure.restrict_apply_univ, measure_univ] using hm_le_ρ Set.univ
      rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top ρ' s)),
        ENNReal.toReal_sub_of_le hm_le1 ENNReal.one_ne_top,
        ENNReal.toReal_add (measure_ne_top ρ s) (measure_ne_top ρ' sᶜ),
        ENNReal.toReal_one,
        ENNReal.toReal_sub_of_le hle_s (measure_ne_top ρ' s), hreal]
    have ht_eq' : ν' Set.univ = Probability.tvDist ρ ρ' := by
      have h1 : m Set.univ + μ' Set.univ = 1 := by
        rw [← Measure.add_apply, hρ_decomp, measure_univ]
      have h2 : m Set.univ + ν' Set.univ = 1 := by
        rw [← Measure.add_apply, hρ'_decomp, measure_univ]
      have heq : μ' Set.univ = ν' Set.univ :=
        (ENNReal.add_right_inj (measure_ne_top m Set.univ)).mp (h1.trans h2.symm)
      rw [← heq, ht_eq]
    set t : ℝ≥0∞ := Probability.tvDist ρ ρ'
    have ht_ne_top : t ≠ ⊤ := tvDist_ne_top ρ ρ'
    let γ_diag : Measure (Z × Z) := m.map (fun z => (z, z))
    let γ_off : Measure (Z × Z) := t⁻¹ • (μ'.prod ν')
    let γ : Measure (Z × Z) := γ_diag + γ_off
    have hdiag_meas : Measurable (fun z : Z => (z, z)) := measurable_id.prodMk measurable_id
    have hγ_coup : IsCoupling ρ ρ' γ := by
      constructor
      · simp only [γ, γ_diag, γ_off, Measure.map_add _ _ measurable_fst]
        rw [Measure.map_map measurable_fst hdiag_meas]
        have hid : (Prod.fst ∘ fun z : Z => (z, z)) = id := rfl
        rw [hid, Measure.map_id]
        have hfst : (t⁻¹ • (μ'.prod ν')).map Prod.fst = t⁻¹ • (ν' Set.univ • μ') := by
          ext A hA
          rw [Measure.map_apply measurable_fst hA, Measure.smul_apply, Measure.smul_apply,
            Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Z) := by ext p; simp
          rw [hpre, Measure.prod_prod, mul_comm (μ' A)]
        rw [hfst, ht_eq', smul_smul, ENNReal.inv_mul_cancel htv ht_ne_top, one_smul, hρ_decomp]
      · simp only [γ, γ_diag, γ_off]
        rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag_meas]
        have hid : (Prod.snd ∘ fun z : Z => (z, z)) = id := rfl
        rw [hid, Measure.map_id]
        have hsnd : (t⁻¹ • (μ'.prod ν')).map Prod.snd = t⁻¹ • (μ' Set.univ • ν') := by
          ext A hA
          rw [Measure.map_apply measurable_snd hA, Measure.smul_apply, Measure.smul_apply,
            Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hpre : Prod.snd ⁻¹' A = (Set.univ : Set Z) ×ˢ A := by ext p; simp
          rw [hpre, Measure.prod_prod]
        rw [hsnd, ht_eq, smul_smul, ENNReal.inv_mul_cancel htv ht_ne_top, one_smul, hρ'_decomp]
    have hoff_univ : γ_off Set.univ = t := by
      simp only [γ_off, Measure.smul_apply, smul_eq_mul]
      rw [← Set.univ_prod_univ, Measure.prod_prod, ht_eq, ht_eq', ← mul_assoc,
        ENNReal.inv_mul_cancel htv ht_ne_top, one_mul]
    have : IsFiniteMeasure γ_diag := by
      unfold γ_diag
      exact Measure.isFiniteMeasure_map m (fun z => (z, z))
    have : IsFiniteMeasure γ_off := ⟨by rw [hoff_univ]; exact lt_top_iff_ne_top.mpr ht_ne_top⟩
    refine ⟨γ, hγ_coup, ?_⟩
    intro g C hC hmeas hdiag hbdd
    have hint_diag : Integrable (fun p : Z × Z => |g p|) γ_diag :=
      Integrable.of_bound (continuous_abs.measurable.comp hmeas).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_abs]; exact hbdd p)
    have hint_off : Integrable (fun p : Z × Z => |g p|) γ_off :=
      Integrable.of_bound (continuous_abs.measurable.comp hmeas).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_abs]; exact hbdd p)
    rw [show γ = γ_diag + γ_off from rfl, integral_add_measure hint_diag hint_off]
    have h1 : ∫ p, |g p| ∂γ_diag = 0 := by
      unfold γ_diag
      rw [integral_map hdiag_meas.aemeasurable
        (f := fun p : Z × Z => |g p|) (continuous_abs.measurable.comp hmeas).aestronglyMeasurable]
      simp [hdiag]
    have h2 : ∫ p, |g p| ∂γ_off ≤ C * t.toReal := by
      have hmono := integral_mono hint_off (integrable_const C) (fun p => hbdd p)
      rw [integral_const, smul_eq_mul, Measure.real, hoff_univ, mul_comm] at hmono
      exact hmono
    rw [h1, zero_add]
    exact h2

/-- Coordinate-splitting Fubini identity on `Measure.pi (fun _ : Fin (m + 1) => γ)`:
for any bounded measurable `h : (Fin (m + 1) → α) → ℝ` and coordinate `k : Fin (m + 1)`,
`∫ f, h f ∂(Measure.pi fun _ => γ) = ∫ p, (∫ rest, h (k.insertNth p rest) ∂(Measure.pi fun _ => γ)) ∂γ`. -/
theorem integral_pi_split_coord {m : ℕ} {α : Type*} [MeasurableSpace α]
    (γ : Measure α) [IsProbabilityMeasure γ] (k : Fin (m + 1))
    (h : (Fin (m + 1) → α) → ℝ) {C : ℝ} (hmeas : Measurable h) (hbdd : ∀ f, |h f| ≤ C) :
    ∫ f : Fin (m + 1) → α, h f ∂(Measure.pi fun _ : Fin (m + 1) => γ) =
      ∫ p : α, (∫ rest : Fin m → α, h (k.insertNth p rest) ∂(Measure.pi fun _ : Fin m => γ)) ∂γ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) k
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => γ)
      (γ.prod (Measure.pi fun _ : Fin m => γ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) k
  have hmp_symm : MeasurePreserving e.symm
      (γ.prod (Measure.pi fun _ : Fin m => γ))
      (Measure.pi fun _ : Fin (m + 1) => γ) := hmp.symm e
  have hcomp := hmp_symm.integral_comp' (g := h)
  rw [← hcomp]
  have hint_prod : Integrable (fun q : α × (Fin m → α) => h (e.symm q))
      (γ.prod (Measure.pi fun _ : Fin m => γ)) :=
    Integrable.of_bound (hmeas.comp e.symm.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hbdd (e.symm q))
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
  rfl

end MaximalCoupling

end OpenTheory.Foundations.Probability.Coupling
