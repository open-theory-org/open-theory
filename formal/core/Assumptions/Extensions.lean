import Assumptions.Basic
import Assumptions.Sampling
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.ProductMeasure

/-! # Schema extensions beyond fixed sample sizes

A point `Setting X Y O Θ U n` of the base assumption space (`Assumptions.Basic`) has a fixed sample
size `n` and a dataset law `sampling : Measure (Fin n → X × Y)` chosen independently of the
learner. This file adds the three extensions needed to cover the remaining data-generation schemes
of learning theory:

1. **Streams (`StreamSampling`, `Stream.*`)**: infinite sequences of examples in `ℕ → X × Y`,
   covering **online learning**, streaming data, non-stationary / Markovian processes, and
   asymptotic (`n → ∞`) regimes. History-dependent streams are built via Mathlib's Ionescu–Tulcea
   theorem (`ProbabilityTheory.Kernel.traj` / `Kernel.trajMeasure`), and IID streams via
   `Measure.infinitePi`. Finite prefixes recover fixed-`n` sampling (`Stream.prefix_iid`).
2. **Random sample size (`RandomSizeSampling`, `RandomSize.*`)**: measures on the dependent sum
   `Σ n : ℕ, Fin n → X × Y`, covering **sequential and stopping-time designs**, optional stopping,
   Poissonized sampling, and random-horizon experiments. Fixed-`n` laws embed with Dirac size
   marginal (`RandomSize.sizeLaw_ofFixed`), and stopping times on a stream induce random-size
   datasets whose size marginal is the stopping-time law (`RandomSize.sizeLaw_ofStoppingTime`).
3. **Learner-dependent (adaptive) data (`AdaptiveProtocol`)**: coupled learner-state and data
   transitions on `ℕ → U × (X × Y)` via `Kernel.trajMeasure`, covering **active learning**
   (query-dependent examples), **multi-armed and contextual bandits** (arm-dependent rewards), and
   **reinforcement learning** (policy-dependent trajectories). When the example kernels ignore the
   learner state, the induced example stream reduces to a non-adaptive Ionescu–Tulcea stream
   (`AdaptiveProtocol.exampleStream_eq_ofKernels`) and in the constant case to an IID stream
   (`AdaptiveProtocol.exampleStream_eq_iid`).

These extensions are separate types and are not yet fields of `Setting`. No atlas region or
pillar quantity is stated over them yet. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace OpenTheory.Assumptions

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## Helper lemmas for streams and trajectories -/

section Helpers

private def extendIic {Z : Type*} (b : ℕ) (p : (Iic b → Z) × Z) : Iic (b + 1) → Z :=
  fun i => if hi : i.1 ≤ b then p.1 ⟨i.1, mem_Iic.mpr hi⟩ else p.2

private lemma measurable_extendIic {Z : Type*} [MeasurableSpace Z] (b : ℕ) :
    Measurable (extendIic (Z := Z) b) := by
  refine Measurable.of_eval fun i => ?_
  dsimp only [extendIic]
  split_ifs with hi
  · exact (measurable_pi_apply (⟨i.1, mem_Iic.mpr hi⟩ : Iic b)).comp measurable_fst
  · exact measurable_snd

private lemma extendIic_frestrictLe {Z : Type*} (b : ℕ) (ω : ℕ → Z) :
    extendIic b (frestrictLe b ω, ω (b + 1)) = frestrictLe (b + 1) ω := by
  funext i
  dsimp only [extendIic, frestrictLe_apply]
  split_ifs with hi
  · rfl
  · have hi_le : i.1 ≤ b + 1 := mem_Iic.mp i.2
    have hi_eq : i.1 = b + 1 := by omega
    rw [hi_eq]

private lemma eq_of_map_frestrictLe_eq {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure (ℕ → Z)} [IsFiniteMeasure ν]
    (h : ∀ b, μ.map (frestrictLe b) = ν.map (frestrictLe b)) : μ = ν := by
  let F : (I : Finset ℕ) → Measure ((i : I) → (fun _ : ℕ => Z) i.1) := fun I => ν.map I.restrict
  have hF_proj : IsProjectiveMeasureFamily (α := fun _ : ℕ => Z) F := by
    intro I J hJI
    dsimp only [F]
    rw [Measure.map_map (measurable_restrict₂ hJI) (measurable_restrict I),
      restrict₂_comp_restrict hJI]
  have hF_fin : ∀ I, IsFiniteMeasure (F I) := fun I => by
    dsimp only [F]; infer_instance
  have hν_lim : IsProjectiveLimit (α := fun _ : ℕ => Z) ν F := fun I => rfl
  have hμ_lim : IsProjectiveLimit (α := fun _ : ℕ => Z) μ F :=
    (isProjectiveLimit_nat_iff (X := fun _ : ℕ => Z) hF_proj μ).mpr fun b => h b
  exact hμ_lim.unique hν_lim

private lemma trajMeasure_map_frestrictLe_zero {Z : Type*} [MeasurableSpace Z]
    (μ₀ : Measure Z) (κ : (t : ℕ) → Kernel (Iic t → Z) Z) [∀ t, IsMarkovKernel (κ t)] :
    (Kernel.trajMeasure (X := fun _ : ℕ => Z) μ₀ κ).map (frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique (fun _ : Iic 0 => Z)).symm := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]

private lemma map_compProd_forget_snd {α β γ α' : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace α']
    (μ : Measure α) [IsFiniteMeasure μ]
    (η : Kernel α β) [IsMarkovKernel η]
    (ζ : Kernel (α × β) γ) [IsSFiniteKernel ζ]
    (κ : Kernel α' γ) [IsSFiniteKernel κ]
    (f : α → α') (hf : Measurable f)
    (hζ : ∀ a u, ζ (a, u) = κ (f a)) :
    (μ ⊗ₘ (η ⊗ₖ ζ)).map (fun p : α × (β × γ) => (f p.1, p.2.2)) = (μ.map f) ⊗ₘ κ := by
  have hmap_meas : Measurable (fun p : α × (β × γ) => (f p.1, p.2.2)) :=
    (hf.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hmap_meas hs,
    Measure.compProd_apply (hs.preimage hmap_meas),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  refine lintegral_congr fun a => ?_
  have hs_a : MeasurableSet (Prod.mk a ⁻¹' ((fun p : α × (β × γ) => (f p.1, p.2.2)) ⁻¹' s)) :=
    (hs.preimage hmap_meas).preimage measurable_prodMk_left
  rw [Kernel.compProd_apply hs_a]
  have hsec : ∀ u : β,
      ζ (a, u) (Prod.mk u ⁻¹' (Prod.mk a ⁻¹' ((fun p : α × (β × γ) => (f p.1, p.2.2)) ⁻¹' s))) =
        κ (f a) (Prod.mk (f a) ⁻¹' s) := by
    intro u
    rw [hζ a u]
    rfl
  simp_rw [hsec]
  rw [lintegral_const, measure_univ, mul_one]

end Helpers

/-! ## 1. Streams (online learning, `n → ∞`) -/

/-- A stream sampling law: a measure on infinite sequences of examples `ℕ → X × Y`.
Covers online learning, streaming data, Markovian / non-stationary data processes, and
asymptotic (`n → ∞`) regimes. -/
abbrev StreamSampling (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :=
  Measure (ℕ → X × Y)

namespace Stream

/-- Conditional stream law starting from a history up to step `a`, generated by step kernels `κ`
via Mathlib's Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.traj`). -/
def traj (κ : (t : ℕ) → Kernel (Iic t → X × Y) (X × Y)) [∀ t, IsMarkovKernel (κ t)] (a : ℕ) :
    Kernel (Iic a → X × Y) (ℕ → X × Y) :=
  ProbabilityTheory.Kernel.traj (X := fun _ : ℕ => X × Y) κ a

/-- Unconditional stream law generated by an initial example law `μ₀` and history-dependent step
kernels `κ`, via Mathlib's Ionescu–Tulcea construction (`Kernel.trajMeasure`). Covers Markovian,
mixing, and arbitrary history-dependent online streams. -/
def ofKernels (μ₀ : Measure (X × Y))
    (κ : (t : ℕ) → Kernel (Iic t → X × Y) (X × Y)) [∀ t, IsMarkovKernel (κ t)] :
    StreamSampling X Y :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ => X × Y) μ₀ κ

instance isProbabilityMeasure_ofKernels (μ₀ : Measure (X × Y)) [IsProbabilityMeasure μ₀]
    (κ : (t : ℕ) → Kernel (Iic t → X × Y) (X × Y)) [∀ t, IsMarkovKernel (κ t)] :
    IsProbabilityMeasure (ofKernels μ₀ κ) := by
  unfold ofKernels
  infer_instance

/-- An IID stream of examples drawn from `ρ`, via Mathlib's `Measure.infinitePi`. -/
def iid (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] : StreamSampling X Y :=
  Measure.infinitePi (fun _ : ℕ => ρ)

instance isProbabilityMeasure_iid (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (iid ρ) := by
  unfold iid
  infer_instance

/-- The law of the first `k` examples of a stream, obtained by restricting `ℕ → X × Y` to
`Fin k → X × Y`. -/
def firstK (k : ℕ) (S : StreamSampling X Y) : Measure (Fin k → X × Y) :=
  S.map (fun ω (i : Fin k) => ω i.1)

/-- The first `k` examples of an IID stream have the fixed-size IID law `sampleLaw ρ k`. -/
theorem prefix_iid_eq (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (k : ℕ) :
    firstK k (iid ρ) = StatLean.StatisticalLearning.sampleLaw ρ k := by
  unfold firstK iid StatLean.StatisticalLearning.sampleLaw
  have hmeas : Measurable (fun (ω : ℕ → X × Y) (i : Fin k) => ω i.1) :=
    Measurable.of_eval fun i => measurable_pi_apply i.1
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun (ω : ℕ → X × Y) (i : Fin k) => ω i.1) ⁻¹' (Set.univ.pi s) =
      (Finset.range k : Set ℕ).pi (fun n => if h : n < k then s ⟨n, h⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro h n hn
      simp only [dite_eq_left hn]
      exact h ⟨n, hn⟩
    · intro h i
      have hi := h i.1 i.2
      simpa only [dite_eq_left i.2] using hi
  rw [hpre, Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range
      (fun n => ρ (if h : n < k then s ⟨n, h⟩ else Set.univ)) k]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dite_eq_left i.2]
  · intro n _
    split_ifs with h
    · exact hs ⟨n, h⟩
    · exact MeasurableSet.univ

/-- The first `k` examples of an IID stream satisfy the fixed-size `Sampling.IID` primitive. -/
theorem prefix_iid (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (k : ℕ) :
    Sampling.IID ρ (firstK k (iid ρ)) :=
  prefix_iid_eq ρ k

/-- A stream whose initial law and every step kernel are constantly `ρ` is the IID stream `iid ρ`. -/
theorem ofKernels_const (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    ofKernels ρ (fun _ => Kernel.const _ ρ) = iid ρ := by
  refine eq_of_map_frestrictLe_eq fun b => ?_
  induction b with
  | zero =>
    rw [ofKernels, trajMeasure_map_frestrictLe_zero, iid, frestrictLe,
      Measure.infinitePi_map_restrict]
    symm
    refine Measure.pi_eq fun s hs => ?_
    have heq : (MeasurableEquiv.piUnique (fun _ : Iic 0 => X × Y)).symm ⁻¹' Set.univ.pi s =
        s ⟨0, mem_Iic.mpr le_rfl⟩ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro h
        exact h ⟨0, mem_Iic.mpr le_rfl⟩
      · intro hz i
        have hi : i = ⟨0, mem_Iic.mpr le_rfl⟩ := Subsingleton.elim i _
        subst hi
        exact hz
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (.univ_pi hs), heq]
    have hprod : ∏ i : Iic 0, ρ (s i) = ρ (s ⟨0, mem_Iic.mpr le_rfl⟩) := by
      rw [Fintype.prod_unique]
      rfl
    exact hprod.symm
  | succ b ih =>
    have h1 : (ofKernels ρ (fun _ => Kernel.const _ ρ)).map (frestrictLe (b + 1)) =
        ((ofKernels ρ (fun _ => Kernel.const _ ρ)).map (frestrictLe b) ⊗ₘ
          Kernel.const (Iic b → X × Y) ρ).map (extendIic b) := by
      rw [ofKernels,
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => X × Y),
        Measure.map_map (measurable_extendIic b)
          ((measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1)))]
      congr 1
      funext ω
      exact (extendIic_frestrictLe b ω).symm
    rw [h1, ih, iid]
    simp_rw [frestrictLe, Measure.infinitePi_map_restrict]
    symm
    refine Measure.pi_eq fun s hs => ?_
    classical
    rw [Measure.map_apply (measurable_extendIic b) (.univ_pi hs),
      Measure.compProd_apply ((MeasurableSet.univ_pi hs).preimage (measurable_extendIic b))]
    have hpre : ∀ x : Iic b → X × Y,
        Prod.mk x ⁻¹' (extendIic b ⁻¹' Set.univ.pi s) =
          if x ∈ Set.univ.pi
            (fun i : Iic b => s ⟨i.1, mem_Iic.mpr ((mem_Iic.mp i.2).trans (Nat.le_succ b))⟩)
          then s ⟨b + 1, mem_Iic.mpr le_rfl⟩
          else ∅ := by
      intro x
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, extendIic]
      split_ifs with hx
      · constructor
        · intro h
          have hb := h ⟨b + 1, mem_Iic.mpr le_rfl⟩
          have hnot : ¬ (b + 1 ≤ b) := by omega
          simpa only [dite_eq_right hnot] using hb
        · intro hz i
          split_ifs with hi
          · exact hx ⟨i.1, mem_Iic.mpr hi⟩
          · have hi_le : i.1 ≤ b + 1 := mem_Iic.mp i.2
            have hi_eq : i.1 = b + 1 := by omega
            have hsub : i = ⟨b + 1, mem_Iic.mpr le_rfl⟩ := Subtype.ext hi_eq
            rw [hsub]
            exact hz
      · simp only [Set.mem_empty_iff_false, iff_false]
        intro h
        apply hx
        intro i
        have hi : i.1 ≤ b := mem_Iic.mp i.2
        have h' := h ⟨i.1, mem_Iic.mpr (hi.trans (Nat.le_succ b))⟩
        simpa only [dite_eq_left hi] using h'
    let A : Set (Iic b → X × Y) :=
      Set.univ.pi fun i : Iic b => s ⟨i.1, mem_Iic.mpr ((mem_Iic.mp i.2).trans (Nat.le_succ b))⟩
    have hA : MeasurableSet A := .univ_pi fun i => hs _
    have hconst : ∀ x : Iic b → X × Y,
        Kernel.const (Iic b → X × Y) ρ x (Prod.mk x ⁻¹' (extendIic b ⁻¹' Set.univ.pi s)) =
          Set.indicator A (fun _ => ρ (s ⟨b + 1, mem_Iic.mpr le_rfl⟩)) x := by
      intro x
      rw [Kernel.const_apply, hpre x]
      by_cases hx : x ∈ A
      · simp [A, hx]
      · simp [A, hx]
    simp_rw [hconst]
    rw [lintegral_indicator_const hA, Measure.pi_pi]
    have hprod_split :
        ∏ i : Iic (b + 1), ρ (s i) =
          ρ (s ⟨b + 1, mem_Iic.mpr le_rfl⟩) *
            ∏ i : Iic b, ρ (s ⟨i.1, mem_Iic.mpr ((mem_Iic.mp i.2).trans (Nat.le_succ b))⟩) := by
      let emb : Iic b ↪ Iic (b + 1) :=
        ⟨fun i => ⟨i.1, mem_Iic.mpr ((mem_Iic.mp i.2).trans (Nat.le_succ b))⟩,
          fun _ _ hij => Subtype.ext (by simpa using congrArg Subtype.val hij)⟩
      have hinsert : (Finset.univ : Finset (Iic (b + 1))) =
          insert ⟨b + 1, mem_Iic.mpr le_rfl⟩ (Finset.univ.map emb) := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Subtype.mk.injEq, true_iff,
          emb]
        have hk_le : k ≤ b + 1 := mem_Iic.mp hk
        by_cases hkb : k ≤ b
        · right; exact ⟨⟨k, mem_Iic.mpr hkb⟩, trivial, rfl⟩
        · left; omega
      have hnotmem : (⟨b + 1, mem_Iic.mpr le_rfl⟩ : Iic (b + 1)) ∉ Finset.univ.map emb := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
        intro ⟨k, hk⟩ hEq
        have hk_le : k ≤ b := mem_Iic.mp hk
        have hk_eq : k = b + 1 := congrArg Subtype.val hEq
        omega
      rw [hinsert, Finset.prod_insert hnotmem, Finset.prod_map]
      rfl
    exact hprod_split.symm

end Stream

/-! ## 2. Random sample size (sequential and stopping-time designs) -/

/-- A random-size sampling law: a measure on the disjoint union `Σ n : ℕ, Fin n → X × Y` of
datasets of all finite sizes. Covers sequential designs, optional stopping, Poissonized sampling,
and random-horizon experiments. -/
abbrev RandomSizeSampling (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :=
  Measure (Σ n : ℕ, Fin n → X × Y)

namespace RandomSize

/-- Embed a fixed-`n` dataset law `S` into `RandomSizeSampling X Y`. -/
def ofFixed (n : ℕ) (S : Measure (Fin n → X × Y)) : RandomSizeSampling X Y :=
  S.map (fun d : Fin n → X × Y => (⟨n, d⟩ : Σ k : ℕ, Fin k → X × Y))

/-- The sample-size marginal of a random-size sampling law: the pushforward along `Sigma.fst`. -/
def sizeLaw (μ : RandomSizeSampling X Y) : Measure ℕ :=
  μ.map Sigma.fst

/-- A random-size dataset built by drawing the sample size `n` from `ν` and then drawing a dataset
of size `n` from `S n`. Covers Poissonized and mixture-over-horizon designs. -/
def ofSizeLaw (ν : Measure ℕ) (S : (n : ℕ) → Measure (Fin n → X × Y)) :
    RandomSizeSampling X Y :=
  ν.bind fun n => ofFixed n (S n)

/-- The stream filtration after observing the first `k` examples, at indices strictly below `k`. -/
def prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → X × Y)) where
  seq k := Filtration.piFinset (X := fun _ : ℕ => X × Y) (Finset.range k)
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono h)
  le' k := Filtration.piFinset.le (Finset.range k)

/-- A finite stopping time for the prefix filtration. The event `τ ω = k` is determined
measurably by `ω 0, …, ω (k - 1)`, exactly the examples retained when the sample size is `k`.
At time zero the prefix is empty. -/
def IsStoppingTime (τ : (ℕ → X × Y) → ℕ) : Prop :=
  MeasureTheory.IsStoppingTime prefixFiltration (fun ω => (τ ω : WithTop ℕ))

/-- A deterministic sample size is a stopping time. -/
theorem isStoppingTime_const (n : ℕ) : IsStoppingTime (fun _ : ℕ → X × Y => n) :=
  MeasureTheory.isStoppingTime_const prefixFiltration n

open Classical in
/-- Stop at the first hit of a measurable set or after `N + 1` observations, whichever happens
first. The hitting example is included, so a hit at index `i` gives sample size `i + 1`. -/
theorem isStoppingTime_firstHit (A : Set (X × Y)) (hA : MeasurableSet A) (N : ℕ) :
    IsStoppingTime (fun ω => Nat.find (show ∃ i, i = N ∨ ω i ∈ A from ⟨N, Or.inl rfl⟩) + 1) := by
  let hExists (ω : ℕ → X × Y) : ∃ i, i = N ∨ ω i ∈ A := ⟨N, Or.inl rfl⟩
  intro k
  change MeasurableSet[prefixFiltration k] {ω |
    ((Nat.find (hExists ω) + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)}
  have hevent :
      {ω | ((Nat.find (hExists ω) + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)} =
      ⋃ i : Fin k, {ω | i.val = N ∨ ω i ∈ A} := by
    apply Set.ext
    intro ω
    calc
      _ ↔ Nat.find (hExists ω) + 1 ≤ k := WithTop.coe_le_coe
      _ ↔ Nat.find (hExists ω) < k := Nat.lt_iff_add_one_le.symm
      _ ↔ ∃ i < k, i = N ∨ ω i ∈ A := Nat.find_lt_iff _ _
      _ ↔ _ := by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hi, hmem⟩ => ⟨⟨i, hi⟩, hmem⟩, fun ⟨i, hmem⟩ => ⟨i, i.isLt, hmem⟩⟩
  rw [hevent]
  refine MeasurableSet.iUnion fun i => ?_
  change MeasurableSet[prefixFiltration k] ({ω | i.val = N} ∪ (fun ω => ω i) ⁻¹' A)
  refine (MeasurableSet.const (i.val = N) : MeasurableSet[prefixFiltration k] {ω | i.val = N}).union ?_
  change MeasurableSet[Filtration.piFinset (X := fun _ : ℕ => X × Y) (Finset.range k)]
    ((fun ω : ℕ → X × Y => ω i) ⁻¹' A)
  let j : ↥(Finset.range k) := ⟨i, Finset.mem_range.mpr i.isLt⟩
  change MeasurableSet[MeasurableSpace.pi.comap (Finset.range k).restrict]
    ((fun ω : ℕ → X × Y => ((Finset.range k).restrict ω) j) ⁻¹' A)
  exact hA.preimage ((measurable_pi_apply j).comp (comap_measurable (Finset.range k).restrict))

/-- A random-size dataset formed by retaining the first `τ ω` examples of a stream.
Any index, possibly depending on the whole stream (measurability is needed only for
`sizeLaw_ofRandomIndex`). -/
def ofRandomIndex (τ : (ℕ → X × Y) → ℕ) (S : StreamSampling X Y) :
    RandomSizeSampling X Y :=
  S.map fun ω => ⟨τ ω, fun i : Fin (τ ω) => ω i.1⟩

/-- A random-size dataset formed by retaining the prefix selected by an adapted stopping time. -/
def ofStoppingTime (τ : (ℕ → X × Y) → ℕ) (_hτ : IsStoppingTime τ)
    (S : StreamSampling X Y) : RandomSizeSampling X Y :=
  ofRandomIndex τ S

private lemma measurable_sigma_fst :
    Measurable (Sigma.fst : (Σ n : ℕ, Fin n → X × Y) → ℕ) := by
  intro s _
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet
    ((fun d : Fin n → X × Y => (⟨n, d⟩ : Σ k : ℕ, Fin k → X × Y)) ⁻¹' (Sigma.fst ⁻¹' s))
  by_cases hn : n ∈ s
  · have : (fun d : Fin n → X × Y => (⟨n, d⟩ : Σ k : ℕ, Fin k → X × Y)) ⁻¹' (Sigma.fst ⁻¹' s) =
        Set.univ := by ext; simp [hn]
    rw [this]; exact MeasurableSet.univ
  · have : (fun d : Fin n → X × Y => (⟨n, d⟩ : Σ k : ℕ, Fin k → X × Y)) ⁻¹' (Sigma.fst ⁻¹' s) =
        ∅ := by ext; simp [hn]
    rw [this]; exact MeasurableSet.empty

private lemma measurable_sigma_mk (n : ℕ) :
    Measurable (fun d : Fin n → X × Y => (⟨n, d⟩ : Σ k : ℕ, Fin k → X × Y)) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs n

/-- Embedding a fixed-`n` probability law yields a random-size law whose size marginal is the
Dirac mass at `n`. -/
theorem sizeLaw_ofFixed (n : ℕ) (S : Measure (Fin n → X × Y)) [IsProbabilityMeasure S] :
    sizeLaw (ofFixed n S) = Measure.dirac n := by
  unfold sizeLaw ofFixed
  rw [Measure.map_map measurable_sigma_fst (measurable_sigma_mk n)]
  have hcomp : Sigma.fst ∘ (fun d : Fin n → X × Y => (⟨n, d⟩ : Σ k : ℕ, Fin k → X × Y)) =
      fun _ => n := rfl
  rw [hcomp, Measure.map_const, measure_univ, one_smul]

/-- The size marginal of a dataset selected by a measurable random index is the law of the index. -/
theorem sizeLaw_ofRandomIndex {τ : (ℕ → X × Y) → ℕ} (hτ : Measurable τ)
    (S : StreamSampling X Y) :
    sizeLaw (ofRandomIndex τ S) = S.map τ := by
  unfold sizeLaw ofRandomIndex
  have hstop : Measurable (fun ω : ℕ → X × Y =>
      (⟨τ ω, fun i : Fin (τ ω) => ω i.1⟩ : Σ n : ℕ, Fin n → X × Y)) := by
    intro A hA
    have hpre : (fun ω : ℕ → X × Y =>
        (⟨τ ω, fun i : Fin (τ ω) => ω i.1⟩ : Σ n : ℕ, Fin n → X × Y)) ⁻¹' A =
        ⋃ n : ℕ, {ω | τ ω = n} ∩
          {ω | (fun i : Fin n => ω i.1) ∈ (Sigma.mk n) ⁻¹' A} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨τ ω, rfl, h⟩
      · rintro ⟨n, hn, hmem⟩
        subst hn
        exact hmem
    rw [hpre]
    refine MeasurableSet.iUnion fun n => (hτ (measurableSet_singleton n)).inter ?_
    have hres : Measurable (fun (ω : ℕ → X × Y) (i : Fin n) => ω i.1) :=
      Measurable.of_eval fun i => measurable_pi_apply i.1
    exact hres (MeasurableSpace.measurableSet_iInf.mp hA n)
  rw [Measure.map_map measurable_sigma_fst hstop]
  rfl

/-- The size marginal of a stopped dataset is the pushforward law of the stopping time. -/
theorem sizeLaw_ofStoppingTime {τ : (ℕ → X × Y) → ℕ} (hτ : IsStoppingTime τ)
    (S : StreamSampling X Y) : sizeLaw (ofStoppingTime τ hτ S) = S.map τ := by
  apply sizeLaw_ofRandomIndex _ S
  have hstop : MeasureTheory.IsStoppingTime prefixFiltration
      (fun ω => (τ ω : WithTop ℕ)) := hτ
  intro A _
  rw [show τ ⁻¹' A = ⋃ n ∈ A, {ω | τ ω = n} by ext ω; simp]
  refine MeasurableSet.biUnion (Set.to_countable A) fun n _ => prefixFiltration.le n _ ?_
  have hevent : {ω | (τ ω : WithTop ℕ) = (n : WithTop ℕ)} = {ω | τ ω = n} := by
    ext ω
    exact WithTop.coe_inj
  rw [← hevent]
  exact hstop.measurableSet_eq_of_countable n

end RandomSize

/-! ## 3. Learner-dependent (adaptive) data (active learning, bandits, RL) -/

/-- An adaptive data-generation protocol coupling a learner state in `U` with examples in `X × Y`.
At round `0`, the learner initializes `u₀ ~ initState` and observes `z₀ ~ initData u₀`. At each
subsequent round `t + 1`, given the full interaction history `(u₀, z₀), …, (u_t, z_t)`, the learner
updates its state via `stateStep t` to `u_{t+1}` and the environment generates the next example
`z_{t+1}` from `dataStep t` given both the history and `u_{t+1}`.

This schema covers:
- **Active learning**: `u_t` holds the learner's query (and belief state), and `dataStep` returns
  the labeled example for that query.
- **Bandits**: `u_t` holds the chosen arm (and algorithm state), and `dataStep` returns the
  context/reward for that arm.
- **Reinforcement learning**: `u_t` holds the agent's action/policy state, and `dataStep` returns
  the next environment transition/reward given history and action. -/
structure AdaptiveProtocol (X Y U : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] where
  /-- Initial law of the learner state `u₀`. -/
  initState : Measure U
  /-- Kernel generating the first example `z₀` given the initial learner state `u₀`. -/
  initData : Kernel U (X × Y)
  /-- Learner state transition kernel: generates `u_{t+1}` from the history up to round `t`. -/
  stateStep : (t : ℕ) → Kernel (Iic t → U × (X × Y)) U
  /-- Environment example kernel: generates `z_{t+1}` from the history and new state `u_{t+1}`. -/
  dataStep : (t : ℕ) → Kernel ((Iic t → U × (X × Y)) × U) (X × Y)

namespace AdaptiveProtocol

variable [MeasurableSpace U] (P : AdaptiveProtocol X Y U)

/-- Joint law of the initial state and first example `(u₀, z₀)`. -/
def initJoint : Measure (U × (X × Y)) :=
  P.initState ⊗ₘ P.initData

/-- Combined round-`t` transition kernel on the product space `U × (X × Y)`: update the learner
state, then generate the next example given history and new state. -/
def stepKernel (t : ℕ) : Kernel (Iic t → U × (X × Y)) (U × (X × Y)) :=
  P.stateStep t ⊗ₖ P.dataStep t

instance isProbabilityMeasure_initJoint [IsProbabilityMeasure P.initState]
    [IsMarkovKernel P.initData] : IsProbabilityMeasure P.initJoint := by
  unfold initJoint
  infer_instance

instance isMarkovKernel_stepKernel (t : ℕ) [IsMarkovKernel (P.stateStep t)]
    [IsMarkovKernel (P.dataStep t)] : IsMarkovKernel (P.stepKernel t) := by
  unfold stepKernel
  infer_instance

/-- The joint law of all learner states and examples on `ℕ → U × (X × Y)`, built via Mathlib's
Ionescu–Tulcea `Kernel.trajMeasure` (and `Kernel.traj`). -/
def jointLaw [∀ t, IsMarkovKernel (P.stateStep t)] [∀ t, IsMarkovKernel (P.dataStep t)] :
    Measure (ℕ → U × (X × Y)) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ => U × (X × Y)) P.initJoint P.stepKernel

instance isProbabilityMeasure_jointLaw [IsProbabilityMeasure P.initState]
    [IsMarkovKernel P.initData] [∀ t, IsMarkovKernel (P.stateStep t)]
    [∀ t, IsMarkovKernel (P.dataStep t)] : IsProbabilityMeasure P.jointLaw := by
  unfold jointLaw
  infer_instance

/-- The marginal stream of examples observed under an adaptive protocol. -/
def exampleStream [∀ t, IsMarkovKernel (P.stateStep t)] [∀ t, IsMarkovKernel (P.dataStep t)] :
    StreamSampling X Y :=
  P.jointLaw.map fun ω t => (ω t).2

/-- The marginal stream of learner states under an adaptive protocol. -/
def stateStream [∀ t, IsMarkovKernel (P.stateStep t)] [∀ t, IsMarkovKernel (P.dataStep t)] :
    Measure (ℕ → U) :=
  P.jointLaw.map fun ω t => (ω t).1

/-- A protocol is non-adaptive with respect to `(μ₀, κ)` when its initial example kernel is
constantly `μ₀` (independent of `u₀`) and each example step kernel depends only on the example
history `fun i => (h i).2`, ignoring all learner states. -/
def NonAdaptive (μ₀ : Measure (X × Y))
    (κ : (t : ℕ) → Kernel (Iic t → X × Y) (X × Y)) : Prop :=
  (∀ u, P.initData u = μ₀) ∧
    (∀ t h u, P.dataStep t (h, u) = κ t (fun i => (h i).2))

/-- **Non-adaptive reduction**: if an adaptive protocol's example kernels ignore the learner state
and agree with `(μ₀, κ)`, then its induced example stream equals the non-adaptive Ionescu–Tulcea
stream `Stream.ofKernels μ₀ κ`. -/
theorem exampleStream_eq_ofKernels
    [IsProbabilityMeasure P.initState]
    [IsMarkovKernel P.initData]
    [∀ t, IsMarkovKernel (P.stateStep t)]
    [∀ t, IsMarkovKernel (P.dataStep t)]
    {μ₀ : Measure (X × Y)} [IsProbabilityMeasure μ₀]
    {κ : (t : ℕ) → Kernel (Iic t → X × Y) (X × Y)} [∀ t, IsMarkovKernel (κ t)]
    (hnon : P.NonAdaptive μ₀ κ) :
    P.exampleStream = Stream.ofKernels μ₀ κ := by
  obtain ⟨hinit, hstep⟩ := hnon
  have hproj_meas : Measurable (fun (ω : ℕ → U × (X × Y)) (t : ℕ) => (ω t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  refine eq_of_map_frestrictLe_eq fun b => ?_
  induction b with
  | zero =>
    rw [exampleStream, Measure.map_map (measurable_frestrictLe 0) hproj_meas]
    have hcomm : frestrictLe 0 ∘ (fun (ω : ℕ → U × (X × Y)) (t : ℕ) => (ω t).2) =
        (fun (h : Iic 0 → U × (X × Y)) (i : Iic 0) => (h i).2) ∘ frestrictLe 0 := rfl
    have hproj0 : Measurable (fun (h : Iic 0 → U × (X × Y)) (i : Iic 0) => (h i).2) :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
    rw [hcomm, ← Measure.map_map hproj0 (measurable_frestrictLe 0),
      jointLaw, trajMeasure_map_frestrictLe_zero,
      Stream.ofKernels, trajMeasure_map_frestrictLe_zero,
      Measure.map_map hproj0 (MeasurableEquiv.measurable _)]
    have hcomm2 : (fun (h : Iic 0 → U × (X × Y)) (i : Iic 0) => (h i).2) ∘
        (MeasurableEquiv.piUnique (fun _ : Iic 0 => U × (X × Y))).symm =
        (MeasurableEquiv.piUnique (fun _ : Iic 0 => X × Y)).symm ∘ Prod.snd := rfl
    rw [hcomm2, ← Measure.map_map (MeasurableEquiv.measurable _) measurable_snd]
    congr 1
    ext s hs
    rw [initJoint, Measure.map_apply measurable_snd hs,
      Measure.compProd_apply (hs.preimage measurable_snd)]
    have hsec : ∀ u : U, P.initData u (Prod.mk u ⁻¹' (Prod.snd ⁻¹' s)) = μ₀ s := fun u => by
      rw [hinit u]; rfl
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  | succ b ih =>
    have hprojb : Measurable (fun (h : Iic b → U × (X × Y)) (i : Iic b) => (h i).2) :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
    have hjoint_next :
        P.jointLaw.map (fun ω => (frestrictLe b ω, ω (b + 1))) =
          P.jointLaw.map (frestrictLe b) ⊗ₘ P.stepKernel b :=
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => U × (X × Y))).symm
    have hmap_pair :
        P.exampleStream.map (fun ω => (frestrictLe b ω, ω (b + 1))) =
          (Stream.ofKernels μ₀ κ).map (fun ω => (frestrictLe b ω, ω (b + 1))) := by
      have hpair_meas : Measurable (fun ω : ℕ → X × Y => (frestrictLe b ω, ω (b + 1))) :=
        (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
      have hpair_joint_meas :
          Measurable (fun ω : ℕ → U × (X × Y) => (frestrictLe b ω, ω (b + 1))) :=
        (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
      have hf_meas : Measurable (fun p : (Iic b → U × (X × Y)) × (U × (X × Y)) =>
          ((fun i => (p.1 i).2), p.2.2)) :=
        (hprojb.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
      rw [exampleStream, Measure.map_map hpair_meas hproj_meas]
      have hcomp_eq : (fun ω : ℕ → X × Y => (frestrictLe b ω, ω (b + 1))) ∘
          (fun (ω : ℕ → U × (X × Y)) (t : ℕ) => (ω t).2) =
          (fun p : (Iic b → U × (X × Y)) × (U × (X × Y)) => ((fun i => (p.1 i).2), p.2.2)) ∘
          (fun ω => (frestrictLe b ω, ω (b + 1))) := rfl
      rw [hcomp_eq, ← Measure.map_map hf_meas hpair_joint_meas, hjoint_next, stepKernel]
      rw [map_compProd_forget_snd (P.jointLaw.map (frestrictLe b)) (P.stateStep b) (P.dataStep b)
        (κ b) (fun h i => (h i).2) hprojb (hstep b)]
      have hmarg : (P.jointLaw.map (frestrictLe b)).map (fun h i => (h i).2) =
          P.exampleStream.map (frestrictLe b) := by
        rw [exampleStream, Measure.map_map hprojb (measurable_frestrictLe b),
          Measure.map_map (measurable_frestrictLe b) hproj_meas]
        rfl
      rw [hmarg, ih, Stream.ofKernels,
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => X × Y)]
    have hpair_meas : Measurable (fun ω : ℕ → X × Y => (frestrictLe b ω, ω (b + 1))) :=
      (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
    have hL : P.exampleStream.map (frestrictLe (b + 1)) =
        (P.exampleStream.map (fun ω => (frestrictLe b ω, ω (b + 1)))).map (extendIic b) := by
      rw [Measure.map_map (measurable_extendIic b) hpair_meas]
      congr 1; funext ω; exact (extendIic_frestrictLe b ω).symm
    have hR : (Stream.ofKernels μ₀ κ).map (frestrictLe (b + 1)) =
        ((Stream.ofKernels μ₀ κ).map (fun ω => (frestrictLe b ω, ω (b + 1)))).map (extendIic b) := by
      rw [Measure.map_map (measurable_extendIic b) hpair_meas]
      congr 1; funext ω; exact (extendIic_frestrictLe b ω).symm
    rw [hL, hR, hmap_pair]

/-- Corollary: if an adaptive protocol's example kernels are constantly `ρ` (ignoring both history
and learner state), its induced example stream is the IID stream `Stream.iid ρ`. -/
theorem exampleStream_eq_iid
    [IsProbabilityMeasure P.initState]
    [IsMarkovKernel P.initData]
    [∀ t, IsMarkovKernel (P.stateStep t)]
    [∀ t, IsMarkovKernel (P.dataStep t)]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (hinit : ∀ u, P.initData u = ρ)
    (hstep : ∀ t h u, P.dataStep t (h, u) = ρ) :
    P.exampleStream = Stream.iid ρ := by
  rw [P.exampleStream_eq_ofKernels (μ₀ := ρ) (κ := fun _ => Kernel.const _ ρ) ⟨hinit, hstep⟩,
    Stream.ofKernels_const]

end AdaptiveProtocol

end OpenTheory.Assumptions
