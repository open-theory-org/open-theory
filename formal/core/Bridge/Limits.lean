import Assumptions.Sampling

/-! # Limits of sample-based tests

The bridge from assumption-space predicates to tests is constrained by the dataset law:
averaging IID laws preserves a uniform rejection bound, and deterministic tasks that agree
almost everywhere give the same observations under sampling that avoids their disagreement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Bridge.Limits

open OpenTheory.Assumptions
open StatLean.StatisticalLearning (sampleLaw)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- The finite IID sample law is measurable on the subtype of probability measures,
for any measurable sample space. -/
theorem measurable_sampleLaw {Z : Type*} [MeasurableSpace Z] (n : ℕ) :
    Measurable (fun ρ : {ρ : Measure Z // IsProbabilityMeasure ρ} => sampleLaw ρ.val n) := by
  classical
  refine Measure.measurable_of_measurable_coe _ ?_
  let boxes : Set (Set (Fin n → Z)) :=
    Set.pi Set.univ '' Set.pi Set.univ (fun _ => {s : Set Z | MeasurableSet s})
  have hgen : MeasurableSpace.pi = MeasurableSpace.generateFrom boxes :=
    generateFrom_pi.symm
  have hpi : IsPiSystem boxes := isPiSystem_pi
  intro u hu
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable
      (fun ρ : {ρ : Measure Z // IsProbabilityMeasure ρ} => sampleLaw ρ.val n s))
    hgen hpi ?_ ?_ ?_ ?_ u hu
  · simpa only [measure_empty] using (measurable_const (a := (0 : ℝ≥0∞)))
  · rintro _ ⟨s, hs, rfl⟩
    have hbox (ρ : {ρ : Measure Z // IsProbabilityMeasure ρ}) :
        sampleLaw ρ.val n (Set.pi Set.univ s) = ∏ i, ρ.val (s i) := by
      have := ρ.property
      exact Measure.pi_pi _ s
    simp_rw [hbox]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (Set.mem_univ i))).comp measurable_subtype_coe
  · intro s hs hm
    have hcompl (ρ : {ρ : Measure Z // IsProbabilityMeasure ρ}) :
        sampleLaw ρ.val n sᶜ = 1 - sampleLaw ρ.val n s := by
      have := ρ.property
      rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    simp_rw [hcompl]
    exact measurable_const.sub hm
  · intro f hf hfm hm
    simp_rw [measure_iUnion hf hfm]
    exact Measurable.tsum hm

/-- A uniform IID level bound also bounds power against mixtures of those IID laws.
The finite-product law is assumed almost everywhere measurable under the mixing measure. -/
theorem mixtureOfIID_undetectable
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))}
    [IsProbabilityMeasure M] {S : Measure (Fin n → X × Y)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hSample : AEMeasurable (fun ρ => sampleLaw ρ n) M)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ) (_hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α := by
  change S = M.bind (fun ρ => sampleLaw ρ n) at hS
  rw [hS, Measure.lintegral_bind hSample hφ.aemeasurable]
  calc
    _ ≤ ∫⁻ _ρ, α ∂M := lintegral_mono_ae (hM.mono fun ρ hρ => hLevel ρ hρ.1 hρ.2)
    _ = α := by simp

/-- A uniform IID level bound applies to mixtures concentrated on probability laws,
with almost-everywhere measurability supplied by the finite sample-law map. -/
theorem mixtureOfIID_undetectable'
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))}
    [IsProbabilityMeasure M] {S : Measure (Fin n → X × Y)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ) (_hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α := by
  let P : Set (Measure (X × Y)) := {ρ | IsProbabilityMeasure ρ}
  have hP : MeasurableSet P := by
    simpa only [P, Set.preimage, Set.mem_singleton_iff, ← isProbabilityMeasure_iff] using
      (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have hMP : M.restrict P = M :=
    Measure.restrict_eq_self_of_ae_mem (hM.mono fun _ hρ => hρ.2)
  have hSample : AEMeasurable (fun ρ => sampleLaw ρ n) M := by
    rw [← hMP]
    exact aemeasurable_restrict_of_measurable_subtype hP (measurable_sampleLaw n)
  exact mixtureOfIID_undetectable hM hSample hS hφ _hφ_one hLevel

/-- Almost everywhere equal deterministic targets give identical IID dataset laws at every size. -/
theorem untestable_of_ae_eq {P : Measure X} {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g) (n : ℕ) :
    sampleLaw (dataLaw P (Kernel.deterministic f hf)) n =
      sampleLaw (dataLaw P (Kernel.deterministic g hg)) n := by
  have hLaw : dataLaw P (Kernel.deterministic f hf) =
      dataLaw P (Kernel.deterministic g hg) := by
    apply Measure.compProd_congr
    filter_upwards [hfg] with x hx
    simp [Kernel.deterministic_apply, hx]
  rw [hLaw]

/-- Every measurable real target has a measurable discontinuous version under a measure
that gives singletons zero mass. -/
theorem exists_ae_eq_not_continuous {P : Measure ℝ} [NullSingletonClass P]
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, Measurable g ∧ f =ᵐ[P] g ∧ ¬ Continuous g := by
  classical
  by_cases hc : Continuous f
  · let g : ℝ → ℝ := fun x => if x = 0 then f 0 + 1 else f x
    have heq : Set.EqOn f g ({0}ᶜ : Set ℝ) := by
      intro x hx
      have hx0 : x ≠ 0 := by simpa using hx
      simp [g, hx0]
    refine ⟨g, ?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const hf
    · filter_upwards [show ∀ᵐ x ∂P, x ≠ 0 by simp [ae_iff]] with x hx
      exact heq (by simpa using hx)
    · intro hg
      have hclosed : IsClosed {x | f x = g x} := isClosed_eq hc hg
      have hzero : (0 : ℝ) ∈ {x | f x = g x} :=
        closure_minimal heq hclosed ((dense_compl_singleton (0 : ℝ)) 0)
      change f 0 = g 0 at hzero
      simp [g] at hzero
  · exact ⟨f, hf, Filter.EventuallyEq.rfl, hc⟩

/-- A measurable real target has a measurable version that is not Lipschitz for any constant. -/
theorem exists_ae_eq_not_lipschitz {P : Measure ℝ} [NullSingletonClass P]
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, Measurable g ∧ f =ᵐ[P] g ∧ ∀ L : NNReal, ¬ LipschitzWith L g := by
  obtain ⟨g, hg, heq, hnc⟩ := exists_ae_eq_not_continuous (P := P) hf
  exact ⟨g, hg, heq, fun _ hL => hnc hL.continuous⟩

/-- At a fixed design, agreement at every selected input gives identical labelled laws. -/
theorem labelled_eq_of_eqOn {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {x : Fin n → X} (hfg : ∀ i, f (x i) = g (x i)) :
    Sampling.labelled (Kernel.deterministic f hf) x =
      Sampling.labelled (Kernel.deterministic g hg) x := by
  unfold Sampling.labelled
  congr 1
  funext i
  simp [Kernel.deterministic_apply, hfg i]

/-- Random designs give identical labelled laws if the targets agree at every selected input
for almost every design. This applies to the design measure used for sampling without replacement. -/
theorem labelled_eq_of_ae_eq {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {D : Measure (Fin n → X)} (hfg : ∀ᵐ x ∂D, ∀ i, f (x i) = g (x i)) :
    D.bind (Sampling.labelled (Kernel.deterministic f hf)) =
      D.bind (Sampling.labelled (Kernel.deterministic g hg)) :=
  Measure.bind_congr_right (hfg.mono fun _ hx => labelled_eq_of_eqOn hf hg hx)

/-- Absolute continuity of each design marginal transfers population-a.e. agreement to the
random design, even when the selected inputs are dependent. -/
theorem labelled_eq_of_ae_eq_of_marginals {P : Measure X} {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g)
    {D : Measure (Fin n → X)} (hD : ∀ i, D.map (fun x => x i) ≪ P) :
    D.bind (Sampling.labelled (Kernel.deterministic f hf)) =
      D.bind (Sampling.labelled (Kernel.deterministic g hg)) := by
  apply labelled_eq_of_ae_eq hf hg
  exact ae_all_iff.mpr fun i =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hD i).ae_eq hfg)

end OpenTheory.Bridge.Limits
