import Objects.Setup
import Objects.Protocol
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Sampling
import Assumptions.World.Task
import Problems.BridgeContract
import Problems.Dominance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Information-Theoretic Impossibility Limits of Sample- and Design-Based Tests

Layer 5 (`Theorems.Bridge.Impossibility`) upgrades legacy `Bridge/Limits.lean` and the no-go
theorems of `Bridge/Generative/{Rules,CoreBridgeManifest}.lean` onto Layer 2–4 types and inhabits
`Problems.UntestableCert` and `Problems.IsUntestableAt` across `AccessModel.{samples, twoSamples,
fixedDesign}`:

1. **Composite Mixture-of-IID Undetectability** (`measurable_sampleLaw`,
   `mixtureOfIID_undetectable`, `mixtureOfIID_undetectable'`): any level-`α` statistical test on a
   family of IID laws has power at most `α` against every `Sampling.MixtureOfIID` over that family.
2. **Almost-Everywhere Indistinguishability** (`untestable_of_ae_eq`,
   `exists_ae_eq_not_continuous`, `exists_ae_eq_not_lipschitz`, `continuous_iid_integral_eq`,
   `lipschitz_iid_integral_eq`): under any atomless population `[NullSingletonClass P]` on `ℝ`,
   continuous and Lipschitz targets admit discontinuous / non-Lipschitz versions with identical
   IID sample laws at every sample size `n`.
3. **Fixed- and Random-Design Indistinguishability** (`labelled_eq_of_eqOn`, `labelled_eq_of_ae_eq`,
   `labelled_eq_of_ae_eq_of_marginals`): targets agreeing on the design support yield identical
   labelled dataset laws.
4. **Typed `Problems.UntestableCert` & `Problems.IsUntestableAt` Across Three Access Models**:
   - `continuous_untestableCert_twoSamples` / `lipschitz_untestableCert_twoSamples`
     (`AccessModel.twoSamples`, `tv_slack = 0`),
   - `continuous_untestableCert_samples` / `lipschitz_untestableCert_samples`
     (`AccessModel.samples`, `tv_slack = 0`, also derivable by downward simulation via
     `Problems.untestable_of_le`),
   - `fixedDesign_continuous_untestableCert` / `fixedDesign_lipschitz_untestableCert`
     (`AccessModel.fixedDesign`, `tv_slack = 0`),
   plus `Problems.TheoremFamily` exports and kernel-checked Le Cam error lower bounds.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.Objects OpenTheory.Objects.Metrics OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Problems
open StatLean.StatisticalLearning (sampleLaw)
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Bridge.Impossibility

/-! ## 1. Measurability of Finite IID Sample Laws and Mixture-of-IID Undetectability -/

section SampleLaws

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- The finite IID sample law is measurable on the subtype of probability measures, for any
measurable sample space. -/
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

/-- A uniform IID level bound also bounds power against mixtures of those IID laws (when the
finite-product law is almost everywhere measurable under the mixing measure). -/
theorem mixtureOfIID_undetectable
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))}
    [IsProbabilityMeasure M] {S : BatchSampling X Y n}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hSample : AEMeasurable (fun ρ => sampleLaw ρ n) M)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α := by
  change S = M.bind (fun ρ => sampleLaw ρ n) at hS
  rw [hS, Measure.lintegral_bind hSample hφ.aemeasurable]
  calc
    _ ≤ ∫⁻ _ρ, α ∂M := lintegral_mono_ae (hM.mono fun ρ hρ => hLevel ρ hρ.1 hρ.2)
    _ = α := by simp

/-- A uniform IID level bound applies to every mixture concentrated on probability laws, with
almost-everywhere measurability supplied automatically by `measurable_sampleLaw`. -/
theorem mixtureOfIID_undetectable'
    {laws : Set (Measure (X × Y))} {M : Measure (Measure (X × Y))}
    [IsProbabilityMeasure M] {S : BatchSampling X Y n}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ)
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
  exact mixtureOfIID_undetectable hM hSample hS hφ hLevel

/-! ## 2. Almost-Everywhere and Design-Support Indistinguishability -/

/-- Almost everywhere equal deterministic targets give identical joint data laws `P ⊗ₘ κ`. -/
theorem dataLaw_eq_of_ae_eq {P : Measure X} {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g) :
    (World.mk P (Kernel.deterministic f hf)).dataLaw =
      (World.mk P (Kernel.deterministic g hg)).dataLaw := by
  apply Measure.compProd_congr
  filter_upwards [hfg] with x hx
  simp [Kernel.deterministic_apply, hx]

/-- Almost everywhere equal deterministic targets give identical IID dataset laws at every size. -/
theorem untestable_of_ae_eq {P : Measure X} {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g) (n : ℕ) :
    sampleLaw (World.mk P (Kernel.deterministic f hf)).dataLaw n =
      sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n := by
  rw [dataLaw_eq_of_ae_eq hf hg hfg]

/-- Every measurable real target has a measurable discontinuous version under a measure that gives
singletons zero mass. -/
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
  have hnotlip : ∀ L : NNReal, ¬ LipschitzWith L g := by
    intro L hL
    have hcont : Continuous g := hL.continuous
    exact hnc hcont
  exact ⟨g, hg, heq, hnotlip⟩

/-- Sample-access impossibility for continuous targets on atomless `ℝ`: every measurable target `f`
admits a measurable discontinuous target `g` yielding identical test expectations at all `n`. -/
theorem continuous_iid_integral_eq {P : Measure ℝ} [NullSingletonClass P]
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, ∃ hg : Measurable g, ¬ Continuous g ∧
      ∀ (n : ℕ) (φ : (Fin n → ℝ × ℝ) → ℝ≥0∞),
        (∫⁻ d, φ d ∂sampleLaw (World.mk P (Kernel.deterministic f hf)).dataLaw n) =
        (∫⁻ d, φ d ∂sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n) := by
  obtain ⟨g, hg, hfg, hnc⟩ := exists_ae_eq_not_continuous (P := P) hf
  refine ⟨g, hg, hnc, ?_⟩
  intro n φ
  have hlaw := untestable_of_ae_eq hf hg hfg n
  rw [hlaw]

/-- Sample-access impossibility for Lipschitz targets on atomless `ℝ`: every measurable target `f`
admits a measurable non-Lipschitz target `g` yielding identical test expectations at all `n`. -/
theorem lipschitz_iid_integral_eq {P : Measure ℝ} [NullSingletonClass P]
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∃ g : ℝ → ℝ, ∃ hg : Measurable g, (∀ L' : ℝ≥0, ¬ LipschitzWith L' g) ∧
      ∀ (n : ℕ) (φ : (Fin n → ℝ × ℝ) → ℝ≥0∞),
        (∫⁻ d, φ d ∂sampleLaw (World.mk P (Kernel.deterministic f hf)).dataLaw n) =
        (∫⁻ d, φ d ∂sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n) := by
  obtain ⟨g, hg, hfg, hnl⟩ := exists_ae_eq_not_lipschitz (P := P) hf
  refine ⟨g, hg, hnl, ?_⟩
  intro n φ
  have hlaw := untestable_of_ae_eq hf hg hfg n
  rw [hlaw]

/-- At a fixed design, agreement at every selected input gives identical labelled laws. -/
theorem labelled_eq_of_eqOn {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {x : Fin n → X} (hfg : ∀ i, f (x i) = g (x i)) :
    Sampling.labelled (Kernel.deterministic f hf) x =
      Sampling.labelled (Kernel.deterministic g hg) x := by
  unfold Sampling.labelled
  congr 1
  funext i
  simp [Kernel.deterministic_apply, hfg i]

/-- Random designs give identical labelled laws if the targets agree at every selected input for
almost every design (covering sampling without replacement). -/
theorem labelled_eq_of_ae_eq {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    {D : Measure (Fin n → X)} (hfg : ∀ᵐ x ∂D, ∀ i, f (x i) = g (x i)) :
    D.bind (Sampling.labelled (Kernel.deterministic f hf)) =
      D.bind (Sampling.labelled (Kernel.deterministic g hg)) :=
  Measure.bind_congr_right (hfg.mono fun _ hx => labelled_eq_of_eqOn hf hg hx)

/-- Absolute continuity of each design marginal transfers population-a.e. agreement to the random
design, even when selected inputs are dependent. -/
theorem labelled_eq_of_ae_eq_of_marginals {P : Measure X} {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g) (hfg : f =ᵐ[P] g)
    {D : Measure (Fin n → X)} (hD : ∀ i, D.map (fun x => x i) ≪ P) :
    D.bind (Sampling.labelled (Kernel.deterministic f hf)) =
      D.bind (Sampling.labelled (Kernel.deterministic g hg)) := by
  apply labelled_eq_of_ae_eq hf hg
  exact ae_all_iff.mpr fun i =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hD i).ae_eq hfg)

end SampleLaws

/-! ## 3. Inhabiting `Problems.UntestableCert` Across `samples`, `twoSamples`, and `fixedDesign` -/

section UntestableCertificates

/-- Canonical deterministic real-valued batch setup on `(ℝ, P)` with target `f` and IID sampling. -/
def realIIDBatchSetup (P : Measure ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    BatchSetup ℝ ℝ ℝ Unit Unit n where
  world :=
    { population := P
      task := Kernel.deterministic f hf }
  sampling := sampleLaw (World.mk P (Kernel.deterministic f hf)).dataLaw n
  model := fun _ x => x
  algorithm :=
    (DiscreteAlgorithm.mk (Measure.dirac ()) (fun _ _ _ => Measure.dirac ()) id).toAlgorithm
  loss := fun _ _ => 0

/-- Canonical deterministic real-valued batch setup with fixed-design sampling on `xs : Fin n → ℝ`. -/
def realFixedDesignBatchSetup (P : Measure ℝ) {n : ℕ} (xs : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    BatchSetup ℝ ℝ ℝ Unit Unit n where
  world :=
    { population := P
      task := Kernel.deterministic f hf }
  sampling := Sampling.labelled (Kernel.deterministic f hf) xs
  model := fun _ x => x
  algorithm :=
    (DiscreteAlgorithm.mk (Measure.dirac ()) (fun _ _ _ => Measure.dirac ()) id).toAlgorithm
  loss := fun _ _ => 0

/-- Region of setups whose task kernel is a deterministic continuous real function. -/
def ContinuousTaskRegion (n : ℕ) : BatchRegion ℝ ℝ ℝ Unit Unit n :=
  TaskIn {f : ℝ → ℝ | Continuous f}

/-- Region of setups whose task kernel is a deterministic `L`-Lipschitz real function. -/
def LipschitzTaskRegion (L : ℝ≥0) (n : ℕ) : BatchRegion ℝ ℝ ℝ Unit Unit n :=
  TaskIn {f : ℝ → ℝ | Task.Lipschitz L f}

/-- Helper: if `realIIDBatchSetup P n hg ∈ TaskIn T`, then `g ∈ T`. -/
private theorem target_mem_of_realSetup_mem_taskIn {P : Measure ℝ} {n : ℕ}
    {g : ℝ → ℝ} {hg : Measurable g} {T : Set (ℝ → ℝ)}
    (h : realIIDBatchSetup P n hg ∈ (TaskIn T : BatchRegion ℝ ℝ ℝ Unit Unit n)) :
    g ∈ T := by
  obtain ⟨f, hfT, hfdet⟩ := h
  have hfg : f = g := by
    funext x
    have hdirac : Measure.dirac (g x) = Measure.dirac (f x) :=
      (Kernel.deterministic_apply hg x).symm.trans (hfdet x)
    by_contra hne
    have h1 := congrArg (fun μ : Measure ℝ => μ {f x}) hdirac
    simp [Measure.dirac_apply' _ (measurableSet_singleton (f x)), hne] at h1
  exact hfg ▸ hfT

private theorem target_mem_of_fixedDesign_mem_taskIn {P : Measure ℝ} {n : ℕ} {xs : Fin n → ℝ}
    {g : ℝ → ℝ} {hg : Measurable g} {T : Set (ℝ → ℝ)}
    (h : realFixedDesignBatchSetup P xs hg ∈ (TaskIn T : BatchRegion ℝ ℝ ℝ Unit Unit n)) :
    g ∈ T := by
  obtain ⟨f, hfT, hfdet⟩ := h
  have hfg : f = g := by
    funext x
    have hdirac : Measure.dirac (g x) = Measure.dirac (f x) :=
      (Kernel.deterministic_apply hg x).symm.trans (hfdet x)
    by_contra hne
    have h1 := congrArg (fun μ : Measure ℝ => μ {f x}) hdirac
    simp [Measure.dirac_apply' _ (measurableSet_singleton (f x)), hne] at h1
  exact hfg ▸ hfT

/-- **`Problems.UntestableCert` at `AccessModel.twoSamples` (`tv_slack = 0`) for continuous
targets**: even with paired two-sample access `(sampleLaw s.dataLaw n).prod (sampleLaw P_ref n)`,
continuous tasks cannot be distinguished from a.e.-equal discontinuous tasks under atomless `P`. -/
def continuous_untestableCert_twoSamples
    (P : Measure ℝ) [NullSingletonClass P] (refLaw : Measure (ℝ × ℝ)) (n : ℕ) :
    UntestableCert (BatchSetup ℝ ℝ ℝ Unit Unit n)
      ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) (ContinuousTaskRegion n) :=
  let h := exists_ae_eq_not_continuous (P := P) measurable_id
  let g : ℝ → ℝ := h.choose
  let hg : Measurable g := h.choose_spec.1
  let hfg : (id : ℝ → ℝ) =ᵐ[P] g := h.choose_spec.2.1
  let hnc : ¬ Continuous g := h.choose_spec.2.2
  { access := .twoSamples
    obsLaw := fun s => (sampleLaw s.world.dataLaw n).prod (sampleLaw refLaw n)
    witnessIn := realIIDBatchSetup P n measurable_id
    witnessOut := realIIDBatchSetup P n hg
    mem_in := ⟨id, continuous_id, fun x => Kernel.deterministic_apply measurable_id x⟩
    not_mem_out := fun hmem => hnc (target_mem_of_realSetup_mem_taskIn hmem)
    tv_slack := 0
    indistinguishable := by
      have hlaw := untestable_of_ae_eq measurable_id hg hfg n
      show Metrics.tvDist
        ((sampleLaw (World.mk P (Kernel.deterministic id measurable_id)).dataLaw n).prod
          (sampleLaw refLaw n))
        ((sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n).prod
          (sampleLaw refLaw n)) ≤ 0
      rw [hlaw, Metrics.tvDist_self] }

/-- **`Problems.UntestableCert` at `AccessModel.samples` (`tv_slack = 0`) for continuous targets**. -/
def continuous_untestableCert_samples
    (P : Measure ℝ) [NullSingletonClass P] (n : ℕ) :
    UntestableCert (BatchSetup ℝ ℝ ℝ Unit Unit n) (Fin n → ℝ × ℝ) (ContinuousTaskRegion n) :=
  let h := exists_ae_eq_not_continuous (P := P) measurable_id
  let g : ℝ → ℝ := h.choose
  let hg : Measurable g := h.choose_spec.1
  let hfg : (id : ℝ → ℝ) =ᵐ[P] g := h.choose_spec.2.1
  let hnc : ¬ Continuous g := h.choose_spec.2.2
  { access := .samples
    obsLaw := fun s => s.sampling
    witnessIn := realIIDBatchSetup P n measurable_id
    witnessOut := realIIDBatchSetup P n hg
    mem_in := ⟨id, continuous_id, fun x => Kernel.deterministic_apply measurable_id x⟩
    not_mem_out := fun hmem => hnc (target_mem_of_realSetup_mem_taskIn hmem)
    tv_slack := 0
    indistinguishable := by
      have hlaw := untestable_of_ae_eq measurable_id hg hfg n
      show Metrics.tvDist
        (sampleLaw (World.mk P (Kernel.deterministic id measurable_id)).dataLaw n)
        (sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n) ≤ 0
      rw [hlaw, Metrics.tvDist_self] }

/-- **`Problems.UntestableCert` at `AccessModel.twoSamples` (`tv_slack = 0`) for `L`-Lipschitz
targets** (witnessed by the constant zero target vs an a.e.-equal non-Lipschitz version). -/
def lipschitz_untestableCert_twoSamples
    (P : Measure ℝ) [NullSingletonClass P] (refLaw : Measure (ℝ × ℝ)) (L : ℝ≥0) (n : ℕ) :
    UntestableCert (BatchSetup ℝ ℝ ℝ Unit Unit n)
      ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) (LipschitzTaskRegion L n) :=
  let h := exists_ae_eq_not_lipschitz (P := P) (measurable_const (a := (0 : ℝ)))
  let g : ℝ → ℝ := h.choose
  let hg : Measurable g := h.choose_spec.1
  let hfg : (fun _ : ℝ => (0 : ℝ)) =ᵐ[P] g := h.choose_spec.2.1
  let hnl : ∀ L' : ℝ≥0, ¬ LipschitzWith L' g := h.choose_spec.2.2
  { access := .twoSamples
    obsLaw := fun s => (sampleLaw s.world.dataLaw n).prod (sampleLaw refLaw n)
    witnessIn := realIIDBatchSetup P n (measurable_const (a := (0 : ℝ)))
    witnessOut := realIIDBatchSetup P n hg
    mem_in := ⟨fun _ => 0, LipschitzWith.const' 0, fun x => Kernel.deterministic_apply measurable_const x⟩
    not_mem_out := fun hmem => hnl L (target_mem_of_realSetup_mem_taskIn hmem)
    tv_slack := 0
    indistinguishable := by
      have hlaw := untestable_of_ae_eq (measurable_const (a := (0 : ℝ))) hg hfg n
      show Metrics.tvDist
        ((sampleLaw (World.mk P (Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const)).dataLaw n).prod
          (sampleLaw refLaw n))
        ((sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n).prod
          (sampleLaw refLaw n)) ≤ 0
      rw [hlaw, Metrics.tvDist_self] }

/-- **`Problems.UntestableCert` at `AccessModel.samples` (`tv_slack = 0`) for `L`-Lipschitz
targets**. -/
def lipschitz_untestableCert_samples
    (P : Measure ℝ) [NullSingletonClass P] (L : ℝ≥0) (n : ℕ) :
    UntestableCert (BatchSetup ℝ ℝ ℝ Unit Unit n) (Fin n → ℝ × ℝ) (LipschitzTaskRegion L n) :=
  let h := exists_ae_eq_not_lipschitz (P := P) (measurable_const (a := (0 : ℝ)))
  let g : ℝ → ℝ := h.choose
  let hg : Measurable g := h.choose_spec.1
  let hfg : (fun _ : ℝ => (0 : ℝ)) =ᵐ[P] g := h.choose_spec.2.1
  let hnl : ∀ L' : ℝ≥0, ¬ LipschitzWith L' g := h.choose_spec.2.2
  { access := .samples
    obsLaw := fun s => s.sampling
    witnessIn := realIIDBatchSetup P n (measurable_const (a := (0 : ℝ)))
    witnessOut := realIIDBatchSetup P n hg
    mem_in := ⟨fun _ => 0, LipschitzWith.const' 0, fun x => Kernel.deterministic_apply measurable_const x⟩
    not_mem_out := fun hmem => hnl L (target_mem_of_realSetup_mem_taskIn hmem)
    tv_slack := 0
    indistinguishable := by
      have hlaw := untestable_of_ae_eq (measurable_const (a := (0 : ℝ))) hg hfg n
      show Metrics.tvDist
        (sampleLaw (World.mk P (Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const)).dataLaw n)
        (sampleLaw (World.mk P (Kernel.deterministic g hg)).dataLaw n) ≤ 0
      rw [hlaw, Metrics.tvDist_self] }

/-- Every finite design `xs : Fin n → ℝ` misses some point `x_* ∈ ℝ` (using `Infinite ℝ`). -/
private theorem exists_not_mem_range {n : ℕ} (xs : Fin n → ℝ) :
    ∃ x₀ : ℝ, ∀ i : Fin n, xs i ≠ x₀ := by
  have hfin : (Set.range xs).Finite := Set.finite_range xs
  have hinf : (Set.univ \ Set.range xs).Infinite := Set.infinite_univ.sdiff hfin
  obtain ⟨x₀, hx₀⟩ := hinf.nonempty
  refine ⟨x₀, ?_⟩
  intro i hi
  exact hx₀.2 ⟨i, hi⟩

/-- Point-spike perturbation at `x₀`: equals `0` off `{x₀}` and `1` at `x₀`, hence discontinuous
and non-Lipschitz for every constant `L`. -/
private def spikeAt (x₀ : ℝ) : ℝ → ℝ :=
  fun x => if x = x₀ then 1 else 0

private theorem measurable_spikeAt (x₀ : ℝ) : Measurable (spikeAt x₀) :=
  Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const

private theorem not_continuous_spikeAt (x₀ : ℝ) : ¬ Continuous (spikeAt x₀) := by
  intro hc
  have hclosed : IsClosed {x : ℝ | (0 : ℝ) = spikeAt x₀ x} := isClosed_eq continuous_const hc
  have heq : Set.EqOn (fun _ : ℝ => (0 : ℝ)) (spikeAt x₀) ({x₀}ᶜ : Set ℝ) := by
    intro x hx
    have hxne : x ≠ x₀ := by simpa using hx
    simp [spikeAt, hxne]
  have hmem : x₀ ∈ {x : ℝ | (0 : ℝ) = spikeAt x₀ x} :=
    closure_minimal heq hclosed ((dense_compl_singleton x₀) x₀)
  change (0 : ℝ) = spikeAt x₀ x₀ at hmem
  simp [spikeAt] at hmem

private theorem not_lipschitz_spikeAt (x₀ : ℝ) (L : ℝ≥0) : ¬ LipschitzWith L (spikeAt x₀) :=
  fun hL => not_continuous_spikeAt x₀ hL.continuous

/-- **`Problems.UntestableCert` at `AccessModel.fixedDesign` (`tv_slack = 0`) for continuous
targets**: for ANY fixed design `xs : Fin n → ℝ` and ANY population `P`, an off-design spike
produces the exact same labelled dataset law as the constant zero target. -/
def fixedDesign_continuous_untestableCert
    (P : Measure ℝ) {n : ℕ} (xs : Fin n → ℝ) :
    UntestableCert (BatchSetup ℝ ℝ ℝ Unit Unit n) (Fin n → ℝ × ℝ) (ContinuousTaskRegion n) :=
  let h := exists_not_mem_range xs
  let x₀ : ℝ := h.choose
  let hx₀ : ∀ i, xs i ≠ x₀ := h.choose_spec
  { access := .fixedDesign
    obsLaw := fun s => s.sampling
    witnessIn := realFixedDesignBatchSetup P xs (measurable_const (a := (0 : ℝ)))
    witnessOut := realFixedDesignBatchSetup P xs (measurable_spikeAt x₀)
    mem_in := ⟨fun _ => 0, continuous_const, fun x => Kernel.deterministic_apply measurable_const x⟩
    not_mem_out := fun hmem => not_continuous_spikeAt x₀ (target_mem_of_fixedDesign_mem_taskIn hmem)
    tv_slack := 0
    indistinguishable := by
      have hagree : ∀ i, (fun _ : ℝ => (0 : ℝ)) (xs i) = spikeAt x₀ (xs i) := fun i => by
        simp [spikeAt, hx₀ i]
      have hlaw := labelled_eq_of_eqOn (measurable_const (a := (0 : ℝ)))
        (measurable_spikeAt x₀) hagree
      show Metrics.tvDist
        (Sampling.labelled (Kernel.deterministic (fun _ : ℝ => (0 : ℝ)) measurable_const) xs)
        (Sampling.labelled (Kernel.deterministic (spikeAt x₀) (measurable_spikeAt x₀)) xs) ≤ 0
      rw [hlaw, Metrics.tvDist_self] }

/-- **`Problems.UntestableCert` at `AccessModel.fixedDesign` (`tv_slack = 0`) for `L`-Lipschitz
targets**. -/
def fixedDesign_lipschitz_untestableCert
    (P : Measure ℝ) {n : ℕ} (xs : Fin n → ℝ) (L : ℝ≥0) :
    UntestableCert (BatchSetup ℝ ℝ ℝ Unit Unit n) (Fin n → ℝ × ℝ) (LipschitzTaskRegion L n) :=
  let h := exists_not_mem_range xs
  let x₀ : ℝ := h.choose
  let hx₀ : ∀ i, xs i ≠ x₀ := h.choose_spec
  { access := .fixedDesign
    obsLaw := fun s => s.sampling
    witnessIn := realFixedDesignBatchSetup P xs (measurable_const (a := (0 : ℝ)))
    witnessOut := realFixedDesignBatchSetup P xs (measurable_spikeAt x₀)
    mem_in := ⟨fun _ => 0, LipschitzWith.const' 0,
      fun x => Kernel.deterministic_apply measurable_const x⟩
    not_mem_out := fun hmem =>
      not_lipschitz_spikeAt x₀ L (target_mem_of_fixedDesign_mem_taskIn hmem)
    tv_slack := 0
    indistinguishable := by
      have hagree : ∀ i, (fun _ : ℝ => (0 : ℝ)) (xs i) = spikeAt x₀ (xs i) := fun i => by
        simp [spikeAt, hx₀ i]
      have hlaw := labelled_eq_of_eqOn (measurable_const (a := (0 : ℝ)))
        (measurable_spikeAt x₀) hagree
      show Metrics.tvDist
        (Sampling.labelled (Kernel.deterministic (fun _ : ℝ => (0 : ℝ)) measurable_const) xs)
        (Sampling.labelled (Kernel.deterministic (spikeAt x₀) (measurable_spikeAt x₀)) xs) ≤ 0
      rw [hlaw, Metrics.tvDist_self] }

/-- Concrete atomless reference measure on `ℝ`: Lebesgue measure restricted to `[0, 1]`. -/
def unitIntervalLebesgue : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitIntervalLebesgue := by
  constructor
  simp [unitIntervalLebesgue, Real.volume_Icc]

instance : NullSingletonClass unitIntervalLebesgue := by
  constructor
  intro x
  rw [unitIntervalLebesgue, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)

/-- `ContinuousTaskRegion n` is provably untestable with TV slack `0` at `AccessModel.twoSamples`. -/
theorem continuous_isUntestable_twoSamples (n : ℕ) :
    IsUntestableAt .twoSamples (ContinuousTaskRegion n) 0 := by
  let refLaw : Measure (ℝ × ℝ) :=
    (World.mk unitIntervalLebesgue (Kernel.deterministic id measurable_id)).dataLaw
  exact ⟨(Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ), inferInstance,
    continuous_untestableCert_twoSamples unitIntervalLebesgue refLaw n, le_rfl, le_rfl⟩

/-- `ContinuousTaskRegion n` is provably untestable with TV slack `0` at `AccessModel.samples`
(derived cleanly by downward monotonicity `Problems.untestable_of_le` from `twoSamples`). -/
theorem continuous_isUntestable_samples (n : ℕ) :
    IsUntestableAt .samples (ContinuousTaskRegion n) 0 :=
  untestable_of_le samples_le_twoSamples (continuous_isUntestable_twoSamples n)

/-- `ContinuousTaskRegion n` is provably untestable with TV slack `0` at `AccessModel.fixedDesign`. -/
theorem continuous_isUntestable_fixedDesign (n : ℕ) :
    IsUntestableAt .fixedDesign (ContinuousTaskRegion n) 0 :=
  ⟨Fin n → ℝ × ℝ, inferInstance,
    fixedDesign_continuous_untestableCert unitIntervalLebesgue (fun _ => (0 : ℝ)), le_rfl, le_rfl⟩

/-- `LipschitzTaskRegion L n` is provably untestable with TV slack `0` at `AccessModel.twoSamples`. -/
theorem lipschitz_isUntestable_twoSamples (L : ℝ≥0) (n : ℕ) :
    IsUntestableAt .twoSamples (LipschitzTaskRegion L n) 0 := by
  let refLaw : Measure (ℝ × ℝ) :=
    (World.mk unitIntervalLebesgue (Kernel.deterministic (fun _ => (0 : ℝ)) measurable_const)).dataLaw
  exact ⟨(Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ), inferInstance,
    lipschitz_untestableCert_twoSamples unitIntervalLebesgue refLaw L n, le_rfl, le_rfl⟩

/-- `LipschitzTaskRegion L n` is provably untestable with TV slack `0` at `AccessModel.samples`
(derived via `Problems.untestable_of_le`). -/
theorem lipschitz_isUntestable_samples (L : ℝ≥0) (n : ℕ) :
    IsUntestableAt .samples (LipschitzTaskRegion L n) 0 :=
  untestable_of_le samples_le_twoSamples (lipschitz_isUntestable_twoSamples L n)

/-- `LipschitzTaskRegion L n` is provably untestable with TV slack `0` at `AccessModel.fixedDesign`. -/
theorem lipschitz_isUntestable_fixedDesign (L : ℝ≥0) (n : ℕ) :
    IsUntestableAt .fixedDesign (LipschitzTaskRegion L n) 0 :=
  ⟨Fin n → ℝ × ℝ, inferInstance,
    fixedDesign_lipschitz_untestableCert unitIntervalLebesgue (fun _ => (0 : ℝ)) L, le_rfl, le_rfl⟩

/-- Le Cam testing-error lower bound (`≥ 1`) for every measurable test on continuous targets at
`AccessModel.samples` (instantiating `UntestableCert.testing_error_ge`). -/
theorem continuous_samples_testing_error_ge_one (n : ℕ)
    {E : Set (Fin n → ℝ × ℝ)} (hE : MeasurableSet E) :
    1 ≤
      (continuous_untestableCert_samples unitIntervalLebesgue n).obsLaw
        (continuous_untestableCert_samples unitIntervalLebesgue n).witnessIn Eᶜ +
      (continuous_untestableCert_samples unitIntervalLebesgue n).obsLaw
        (continuous_untestableCert_samples unitIntervalLebesgue n).witnessOut E := by
  have h1 : IsProbabilityMeasure
      ((continuous_untestableCert_samples unitIntervalLebesgue n).obsLaw
        (continuous_untestableCert_samples unitIntervalLebesgue n).witnessIn) := by
    change IsProbabilityMeasure
      (sampleLaw (World.mk unitIntervalLebesgue (Kernel.deterministic id measurable_id)).dataLaw n)
    unfold World.dataLaw StatLean.StatisticalLearning.sampleLaw
    infer_instance
  have h2 : IsProbabilityMeasure
      ((continuous_untestableCert_samples unitIntervalLebesgue n).obsLaw
        (continuous_untestableCert_samples unitIntervalLebesgue n).witnessOut) := by
    change IsProbabilityMeasure
      (sampleLaw (World.mk unitIntervalLebesgue (Kernel.deterministic _ _)).dataLaw n)
    unfold World.dataLaw StatLean.StatisticalLearning.sampleLaw
    infer_instance
  have hle := (continuous_untestableCert_samples unitIntervalLebesgue n).testing_error_ge hE
  have hslack : (continuous_untestableCert_samples unitIntervalLebesgue n).tv_slack = 0 := rfl
  rw [hslack, tsub_zero] at hle
  exact hle

/-! ## 4. `TheoremFamily` Exports & Intra-Bridge Dominance -/

/-- Shared guarantee signature for information-theoretic Bridge testability no-go theorems. -/
def untestableNoGoSignature : GuaranteeSignature where
  observable := .bridgeTestability
  operator := .testabilityNoGo
  quantifier := .deterministic
  modality := .nogo

/-- `TheoremFamily` recording mixture-of-IID undetectability on `BatchSetup` at sample size `n`. -/
def mixtureOfIID_nogo_theoremFamily {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} (laws : Set (Measure (X × Y)))
    (φ : (Fin n → X × Y) → ℝ≥0∞) (hφ : Measurable φ) (α : ℝ≥0∞)
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ n) ≤ α) :
    TheoremFamily (BatchSetup X Y O Θ U n) where
  region := Region.ofSampling (fun S =>
    ∃ M : Measure (Measure (X × Y)),
      IsProbabilityMeasure M ∧
      (∀ᵐ ρ ∂M, ρ ∈ laws ∧ IsProbabilityMeasure ρ) ∧
      Sampling.MixtureOfIID M S)
  conclusion := fun s => (∫⁻ d, φ d ∂s.sampling) ≤ α
  family := .bridge
  signature := untestableNoGoSignature
  proved := fun _ hs => by
    obtain ⟨M, _, hM, hS⟩ := hs
    exact mixtureOfIID_undetectable' hM hS hφ hLevel

/-- **Intra-Bridge Dominance**: widening the allowed IID law family `laws₁ ⊆ laws₂` yields a
strictly stronger mixture-of-IID undetectability family when the level bound holds on `laws₂`. -/
theorem mixtureOfIID_nogo_dominates_of_subset {X Y O Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    {n : ℕ} {laws₁ laws₂ : Set (Measure (X × Y))} (hsub : laws₁ ⊆ laws₂)
    (φ : (Fin n → X × Y) → ℝ≥0∞) (hφ : Measurable φ) (α : ℝ≥0∞)
    (hLevel₂ : ∀ ρ ∈ laws₂, IsProbabilityMeasure ρ → (∫⁻ d, φ d ∂sampleLaw ρ n) ≤ α) :
    Dominates
      (mixtureOfIID_nogo_theoremFamily (O := O) (Θ := Θ) (U := U) laws₂ φ hφ α hLevel₂).toClaimSpec
      (mixtureOfIID_nogo_theoremFamily (O := O) (Θ := Θ) (U := U) laws₁ φ hφ α
        (fun ρ hρ => hLevel₂ ρ (hsub hρ))).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro s hs
  obtain ⟨M, hprob, hM, hS⟩ := hs
  exact ⟨M, hprob, hM.mono fun ρ hρ => ⟨hsub hρ.1, hρ.2⟩, hS⟩

end UntestableCertificates

end OpenTheory.Theorems.Bridge.Impossibility
