import Objects.Setup
import Assumptions.World.Sampling
import Mathlib.Probability.Kernel.Representation

/-! # Canonical Disintegration & Uniform-Noise Completeness Across World, Protocol & Setup

Layer 3 (`Assumptions.World.Canonical`) establishes lossless disintegration and uniform-noise
(`unitInterval`) reparameterization completeness across the entire unified Layer 2 `Objects` spine:
* `population_canonical`, `task_canonical`, `world_canonical`, `example_canonical`;
* Finite sampling chains (`sampling_canonical`, `sampling_noise_canonical`,
  `sampling_uniform_canonical`, `chainLaw_const`, `exists_iid_iff_exists_chain`,
  `independent_iff_chainLaw`, `iid_iff_chainLaw`, `iid_exists_chain`, `exists_iid_of_chain`);
* Structured generative & latent worlds (`gen_canonical`, `latent_reparam_marginal`,
  `latent_encoder_canonical`);
* Autoregressive sequence rollouts (`seqRollout_noise_canonical`) and two-level `World.MetaICL`
  (`metaICL_canonical`);
* Factored `InteractiveProtocol` (`interactive_noise_canonical`);
* `PairedSetup` (`pairedSetup_canonical`) and index-dependent `FamilySetup`
  (`familySetup_canonical`).

Uses `namespace OpenTheory.Assumptions.World.Canonical` for zero collision with legacy
`OpenTheory.Assumptions.Canonical` and `OpenTheory.Generative`.
-/

noncomputable section

universe u v w

open MeasureTheory ProbabilityTheory Function Filter
open OpenTheory.Objects OpenTheory.Assumptions.World.Sampling
open scoped ENNReal unitInterval

namespace OpenTheory.Assumptions.World.Canonical

/-! ## 1. Population, Task, and `World` Canonical Forms -/

section WorldCanonical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Population in canonical form**: every probability law on a nonempty standard Borel space is
`volume.map f` for measurable `f : I → X`. -/
theorem population_canonical [StandardBorelSpace X] [Nonempty X] (P : Measure X)
    [IsProbabilityMeasure P] : ∃ f : I → X, Measurable f ∧ volume.map f = P :=
  P.exists_measurable_map_eq

/-- **Task in canonical form**: every Markov kernel into a nonempty standard Borel space is
`x ↦ volume.map (g x)` for jointly measurable `g : X → I → Y`. -/
theorem task_canonical [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∃ g : X → I → Y, Measurable (uncurry g) ∧ ∀ x, volume.map (g x) = κ x :=
  κ.exists_measurable_map_eq_unitInterval

/-- **World in canonical form**: every `World X Y` with probability population and Markov task on
standard Borel nonempty spaces admits uniform-noise maps `(f, g)`. -/
theorem world_canonical [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y]
    (w : World X Y) [IsProbabilityMeasure w.population] [IsMarkovKernel w.task] :
    ∃ (f : I → X) (g : X → I → Y),
      Measurable f ∧ volume.map f = w.population ∧
      Measurable (uncurry g) ∧ ∀ x, volume.map (g x) = w.task x := by
  obtain ⟨f, hf, hmap_f⟩ := population_canonical w.population
  obtain ⟨g, hg, hmap_g⟩ := task_canonical w.task
  exact ⟨f, g, hf, hmap_f, hg, hmap_g⟩

/-- **One example in canonical form**: every probability law on `X × Y` disintegrates into a
`World X Y` with uniform-noise population and task generators. -/
theorem example_canonical [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    ∃ (w : World X Y) (f : I → X) (g : X → I → Y),
      IsProbabilityMeasure w.population ∧ IsMarkovKernel w.task ∧ w.dataLaw = ρ ∧
      Measurable f ∧ volume.map f = w.population ∧
      Measurable (uncurry g) ∧ ∀ x, volume.map (g x) = w.task x := by
  let w : World X Y := ⟨ρ.fst, ρ.condKernel⟩
  obtain ⟨f, g, hf, hmap_f, hg, hmap_g⟩ := world_canonical w
  exact ⟨w, f, g, inferInstance, inferInstance, ρ.disintegrate ρ.condKernel,
    hf, hmap_f, hg, hmap_g⟩

end WorldCanonical

/-! ## 2. Sampling Chain Completeness & IID Characterization -/

section ChainCanonical

variable {Z : Type*} [MeasurableSpace Z]

/-- Every probability measure on `Fin 0 → Z` is the Dirac mass at `Fin.elim0`. -/
theorem eq_dirac_of_fin_zero (S : Measure (Fin 0 → Z)) [IsProbabilityMeasure S] :
    S = Measure.dirac Fin.elim0 := by
  ext s hs
  by_cases h : (Fin.elim0 : Fin 0 → Z) ∈ s
  · have hs' : s = Set.univ := Set.eq_univ_of_forall fun x => by
      rwa [Subsingleton.elim x Fin.elim0]
    simp [hs']
  · have hs' : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (by
      rwa [Subsingleton.elim x Fin.elim0] at hx)
    simp [hs']

/-- **Sampling in canonical form**: every probability dataset law on `Fin n → Z` over a nonempty
standard Borel space is `chainLaw κ` for a Markov `Chain Z n`. -/
theorem sampling_canonical [StandardBorelSpace Z] [Nonempty Z] :
    ∀ {n : ℕ} (S : Measure (Fin n → Z)) [IsProbabilityMeasure S],
      ∃ κ : Chain Z n, (∀ i, IsMarkovKernel (κ i)) ∧ chainLaw κ = S := by
  intro n
  induction n with
  | zero =>
    intro S _
    exact ⟨fun i => i.elim0, fun i => i.elim0, (eq_dirac_of_fin_zero S).symm⟩
  | succ n ih =>
    intro S _
    set μ := S.map (initLast n)
    obtain ⟨κ', hκ', hS'⟩ := ih μ.fst
    let κ : Chain Z (n + 1) :=
      Fin.lastCases (motive := fun i : Fin (n + 1) => Kernel (Fin i → Z) Z) μ.condKernel κ'
    have hinit : κ.init = κ' := by
      funext j
      simp [Chain.init, κ]
    have hlast : κ (Fin.last n) = μ.condKernel := by simp [κ]
    refine ⟨κ, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [hlast]; infer_instance
      | cast j => simpa [κ] using hκ' j
    · rw [chainLaw_succ, hinit, hlast, hS', Measure.disintegrate,
        Measure.map_map (by fun_prop) (by fun_prop)]
      conv_rhs => rw [← Measure.map_id (μ := S)]
      congr 1
      funext d
      exact snocPair_initLast d

/-- **Sampling in noise form**: every probability dataset law on a standard Borel space is
generated by a chain whose step `i` is a jointly measurable map of past examples and uniform noise. -/
theorem sampling_noise_canonical [StandardBorelSpace Z] [Nonempty Z] {n : ℕ}
    (S : Measure (Fin n → Z)) [IsProbabilityMeasure S] :
    ∃ (κ : Chain Z n) (h : (i : Fin n) → (Fin i → Z) → I → Z),
      (∀ i, IsMarkovKernel (κ i)) ∧ chainLaw κ = S ∧
      (∀ i, Measurable (uncurry (h i))) ∧ ∀ i x, volume.map (h i x) = κ i x := by
  obtain ⟨κ, hκ, hS⟩ := sampling_canonical S
  have hstep := fun i => task_canonical (κ i)
  choose h hh hhκ using hstep
  exact ⟨κ, h, hκ, hS, hh, hhκ⟩

/-- Whole-dataset uniform-noise representation. -/
theorem sampling_uniform_canonical [StandardBorelSpace Z] [Nonempty Z] {n : ℕ}
    (S : Measure (Fin n → Z)) [IsProbabilityMeasure S] :
    ∃ F : I → Fin n → Z, Measurable F ∧ volume.map F = S :=
  population_canonical S

/-- A chain of constant kernels generates the product measure `Measure.pi μ`. -/
theorem chainLaw_const :
    ∀ {n : ℕ} (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)],
      chainLaw (fun i => Kernel.const (Fin i → Z) (μ i)) = Measure.pi μ := by
  intro n
  induction n with
  | zero =>
    intro μ _
    rw [chainLaw_zero, eq_dirac_of_fin_zero (Measure.pi μ)]
  | succ n ih =>
    intro μ _
    have ih' := ih (fun j => μ j.castSucc)
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [chainLaw_succ]
    change ((chainLaw fun j : Fin n => Kernel.const (Fin j → Z) (μ j.castSucc)) ⊗ₘ
      Kernel.const (Fin n → Z) (μ (Fin.last n))).map (snocPair n) _ = _
    rw [ih', Measure.compProd_const, Measure.map_apply (measurable_snocPair n)
      (MeasurableSet.univ_pi hs)]
    have hpre : snocPair n ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => s j.castSucc) ×ˢ s (Fin.last n) := by
      ext ⟨d, z⟩
      simp [snocPair, Fin.forall_fin_succ']
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

/-- Marginal of coordinate `i` under a product of probability measures. -/
theorem pi_map_eval_of_prob {n : ℕ} (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) : (Measure.pi μ).map (eval i) = μ i := by
  classical
  rw [Measure.pi_map_eval]
  simp

theorem ignoresPast_exists_eq_pi [Nonempty Z] {n : ℕ} {κ : Chain Z n}
    [∀ i, IsMarkovKernel (κ i)] (h : κ.IgnoresPast) :
    ∃ μ : Fin n → Measure Z, (∀ i, IsProbabilityMeasure (μ i)) ∧
      (∀ i, κ i = Kernel.const (Fin i → Z) (μ i)) ∧ chainLaw κ = Measure.pi μ := by
  obtain ⟨μ, hμ⟩ := h
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    have : IsProbabilityMeasure (κ i fun _ => Classical.arbitrary Z) := inferInstance
    rwa [hμ i, Kernel.const_apply] at this
  have hκ : κ = fun i : Fin n => Kernel.const (Fin i → Z) (μ i) := funext hμ
  refine ⟨μ, hprob, hμ, ?_⟩
  rw [hκ, chainLaw_const]

/-- **IID characterization via causal chains**: `S` is IID iff generated by a Markov chain that
ignores the past and has identical steps. -/
theorem exists_iid_iff_exists_chain [Nonempty Z] {n : ℕ} (S : Measure (Fin n → Z)) :
    (∃ ρ : Measure Z, IsProbabilityMeasure ρ ∧ S = Measure.pi fun _ => ρ) ↔
      ∃ κ : Chain Z n, (∀ i, IsMarkovKernel (κ i)) ∧ κ.IgnoresPast ∧ κ.IdenticalSteps ∧
        chainLaw κ = S := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hS := chainLaw_const (Z := Z) (n := n) fun _ => ρ
    refine ⟨fun i => Kernel.const (Fin i → Z) ρ, fun _ => inferInstance,
      ⟨fun _ => ρ, fun _ => rfl⟩, fun i j => ?_, hS⟩
    rw [hS, pi_map_eval_of_prob, pi_map_eval_of_prob]
  · rintro ⟨κ, hκ, hpast, hid, rfl⟩
    obtain ⟨μ, hμ, -, hpi⟩ := ignoresPast_exists_eq_pi hpast
    have hmarg : ∀ i, (chainLaw κ).map (eval i) = μ i := fun i => by
      rw [hpi, pi_map_eval_of_prob]
    by_cases hn : n = 0
    · subst hn
      refine ⟨Measure.dirac (Classical.arbitrary Z), inferInstance, ?_⟩
      rw [hpi]
      congr 1
      funext i
      exact i.elim0
    · refine ⟨μ ⟨0, Nat.pos_of_ne_zero hn⟩, hμ _, ?_⟩
      rw [hpi]
      congr 1
      funext i
      rw [← hmarg, ← hmarg, hid]

theorem independent_iff_chainLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (ρ : Fin n → Measure (X × Y)) [∀ i, IsProbabilityMeasure (ρ i)]
    (S : BatchSampling X Y n) :
    Independent ρ S ↔ S = chainLaw fun i => Kernel.const (Fin i → X × Y) (ρ i) := by
  rw [chainLaw_const]
  rfl

theorem iid_iff_chainLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (S : BatchSampling X Y n) :
    IID ρ S ↔ S = chainLaw fun i => Kernel.const (Fin i → X × Y) ρ := by
  rw [chainLaw_const (fun _ => ρ)]
  rfl

theorem iid_exists_chain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {S : BatchSampling X Y n} (h : IID ρ S) :
    ∃ κ : Chain (X × Y) n, (∀ i, IsMarkovKernel (κ i)) ∧ κ.IgnoresPast ∧ κ.IdenticalSteps ∧
      chainLaw κ = S := by
  have hS := (iid_iff_chainLaw ρ S).1 h
  refine ⟨fun i => Kernel.const (Fin i → X × Y) ρ, fun _ => inferInstance,
    ⟨fun _ => ρ, fun _ => rfl⟩, fun i j => ?_, hS.symm⟩
  rw [chainLaw_const (fun _ => ρ), pi_map_eval_of_prob, pi_map_eval_of_prob]

theorem exists_iid_of_chain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty X] [Nonempty Y] {n : ℕ}
    (κ : Chain (X × Y) n) [∀ i, IsMarkovKernel (κ i)] (hpast : κ.IgnoresPast)
    (hid : κ.IdenticalSteps) :
    ∃ ρ : Measure (X × Y), IsProbabilityMeasure ρ ∧ IID ρ (chainLaw κ) :=
  (exists_iid_iff_exists_chain (chainLaw κ)).2 ⟨κ, inferInstance, hpast, hid, rfl⟩

end ChainCanonical

/-! ## 3. Generative, Latent, Sequence, MetaICL, Interactive & FamilySetup Completeness -/

/-- **Generative modeling canonical form**: every standard Borel data law and parameterized
generator family `genLaw : Θ → Measure X` admits exact uniform-noise pushforward maps. -/
theorem gen_canonical {X Θ : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (dataLaw : Measure X) (genLaw : Θ → Measure X)
    [IsProbabilityMeasure dataLaw] [∀ θ, IsProbabilityMeasure (genLaw θ)] :
    ∃ (f_data : I → X) (f_gen : Θ → I → X),
      Measurable f_data ∧ volume.map f_data = dataLaw ∧
      (∀ θ, Measurable (f_gen θ) ∧ volume.map (f_gen θ) = genLaw θ) := by
  obtain ⟨f_data, hf_data, hmap_data⟩ := population_canonical dataLaw
  have hgen : ∀ θ, ∃ g : I → X, Measurable g ∧ volume.map g = genLaw θ :=
    fun θ => population_canonical (genLaw θ)
  choose f_gen hf_gen hmap_gen using hgen
  exact ⟨f_data, f_gen, hf_data, hmap_data, fun θ => ⟨hf_gen θ, hmap_gen θ⟩⟩

/-- **Latent-variable generative reparameterization completeness** on `World.Latent`:
for any standard Borel `w : World.Latent X Z` and Markov decoders `decoder : Θ → Kernel Z X`,
the marginal law `decoder θ ∘ₘ w.latentPrior` equals the pushforward of `volume.prod volume`. -/
theorem latent_reparam_marginal {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (w : World.Latent X Z) (decoder : Θ → Kernel Z X)
    [IsProbabilityMeasure w.latentPrior]
    [∀ θ, IsMarkovKernel (decoder θ)] :
    ∃ (z_map : I → Z) (dec_map : Θ → Z → I → X),
      Measurable z_map ∧ volume.map z_map = w.latentPrior ∧
      (∀ θ, Measurable (uncurry (dec_map θ)) ∧
        (volume.prod volume).map (fun p : I × I => dec_map θ (z_map p.1) p.2) =
          decoder θ ∘ₘ w.latentPrior) := by
  obtain ⟨z_map, hz_map, hmap_z⟩ := population_canonical w.latentPrior
  have hdec : ∀ θ, ∃ d : Z → I → X, Measurable (uncurry d) ∧
      ∀ z, volume.map (d z) = decoder θ z :=
    fun θ => task_canonical (decoder θ)
  choose dec_map hdec_meas hdec_eq using hdec
  refine ⟨z_map, dec_map, hz_map, hmap_z, ?_⟩
  intro θ
  refine ⟨hdec_meas θ, ?_⟩
  ext s hs
  have hcomp_meas : Measurable (fun p : I × I => dec_map θ (z_map p.1) p.2) :=
    (hdec_meas θ).comp (hz_map.comp measurable_fst |>.prodMk measurable_snd)
  rw [Measure.map_apply hcomp_meas hs,
    Measure.bind_apply hs (decoder θ).measurable.aemeasurable,
    ← hmap_z, lintegral_map (Kernel.measurable_coe (decoder θ) hs) hz_map,
    Measure.prod_apply (hcomp_meas hs)]
  refine lintegral_congr fun u₁ => ?_
  rw [← hdec_eq θ (z_map u₁)]
  have hslice_meas : Measurable (dec_map θ (z_map u₁)) :=
    (hdec_meas θ).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hslice_meas hs]
  rfl

/-- **Latent-variable encoder canonical form**: every family of Markov encoders admits exact
uniform-noise reparameterization maps. -/
theorem latent_encoder_canonical {X Z Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (encoder : Φ → Kernel X Z) [∀ φ, IsMarkovKernel (encoder φ)] :
    ∃ enc_map : Φ → X → I → Z,
      ∀ φ, Measurable (uncurry (enc_map φ)) ∧ ∀ x, volume.map (enc_map φ x) = encoder φ x := by
  have henc : ∀ φ, ∃ e : X → I → Z, Measurable (uncurry e) ∧
      ∀ x, volume.map (e x) = encoder φ x :=
    fun φ => task_canonical (encoder φ)
  choose enc_map henc_meas henc_eq using henc
  exact ⟨enc_map, fun φ => ⟨henc_meas φ, henc_eq φ⟩⟩

/-- **Autoregressive sequence noise canonical form**: every probability law on `Fin (L + H) → V`
over a standard Borel nonempty alphabet disintegrates into a prompt law and `World.SeqChain`
with uniform-noise generators at every step. -/
theorem seqRollout_noise_canonical {V : Type*} [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] {L H : ℕ}
    (ρ : Measure (Fin (L + H) → V)) [IsProbabilityMeasure ρ] :
    ∃ (prompt : Measure (Fin L → V)) (κ : World.SeqChain V L H)
      (f_prompt : I → Fin L → V)
      (g_next : (t : Fin H) → (Fin (L + t) → V) → I → V),
      IsProbabilityMeasure prompt ∧ (∀ t, IsMarkovKernel (κ t)) ∧
      World.seqRolloutLaw prompt κ = ρ ∧
      Measurable f_prompt ∧ volume.map f_prompt = prompt ∧
      (∀ t, Measurable (uncurry (g_next t)) ∧ ∀ p, volume.map (g_next t p) = κ t p) := by
  obtain ⟨prompt, κ, hprompt, hκ, hseq⟩ := World.seqRollout_canonical (L := L) (H := H) ρ
  obtain ⟨f_prompt, hf_prompt, hmap_prompt⟩ := population_canonical prompt
  have hstep : ∀ (t : Fin H), ∃ g : (Fin (L + t) → V) → I → V,
      Measurable (uncurry g) ∧ ∀ p, volume.map (g p) = κ t p :=
    fun t => task_canonical (κ t)
  choose g_next hg_meas hg_eq using hstep
  exact ⟨prompt, κ, f_prompt, g_next, hprompt, hκ, hseq, hf_prompt, hmap_prompt,
    fun t => ⟨hg_meas t, hg_eq t⟩⟩

/-- **Meta-ICL canonical form**: every standard Borel `World.MetaICL` admits exact uniform-noise
reparameterizations of `metaTaskLaw`, `taskPrompt`, and every rollout kernel `taskNextToken τ t`. -/
theorem metaICL_canonical {TaskParam V : Type*}
    [MeasurableSpace TaskParam] [MeasurableSpace V]
    [StandardBorelSpace TaskParam] [Nonempty TaskParam]
    [StandardBorelSpace V] [Nonempty V] {L H : ℕ}
    (m : World.MetaICL TaskParam V L H)
    [IsProbabilityMeasure m.metaTaskLaw]
    [IsMarkovKernel m.taskPrompt]
    [∀ τ t, IsMarkovKernel (m.taskNextToken τ t)] :
    ∃ (f_task : I → TaskParam)
      (f_prompt : TaskParam → I → Fin L → V)
      (f_next : TaskParam → (t : Fin H) → (Fin (L + t) → V) → I → V),
      Measurable f_task ∧ volume.map f_task = m.metaTaskLaw ∧
      Measurable (uncurry f_prompt) ∧ (∀ τ, volume.map (f_prompt τ) = m.taskPrompt τ) ∧
      (∀ τ t, Measurable (uncurry (f_next τ t)) ∧
        ∀ p, volume.map (f_next τ t p) = m.taskNextToken τ t p) := by
  obtain ⟨f_task, hf_task, hmap_task⟩ := population_canonical m.metaTaskLaw
  obtain ⟨f_prompt, hf_prompt, hmap_prompt⟩ := task_canonical m.taskPrompt
  have hnext : ∀ τ (t : Fin H), ∃ g : (Fin (L + t) → V) → I → V,
      Measurable (uncurry g) ∧ ∀ p, volume.map (g p) = m.taskNextToken τ t p :=
    fun τ t => task_canonical (m.taskNextToken τ t)
  choose f_next hf_next hmap_next using hnext
  exact ⟨f_task, f_prompt, f_next, hf_task, hmap_task, hf_prompt, hmap_prompt,
    fun τ t => ⟨hf_next τ t, hmap_next τ t⟩⟩

/-- **Factored interactive protocol noise completeness**: on standard Borel nonempty
`(Mem, Action, Obs)`, every `InteractiveProtocol` admits uniform-noise reparameterizations for
initial memory, policy, environment, and memory updates at every round `t`. -/
theorem interactive_noise_canonical {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    [StandardBorelSpace Mem] [Nonempty Mem]
    [StandardBorelSpace Action] [Nonempty Action]
    [StandardBorelSpace Obs] [Nonempty Obs]
    (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)]
    [∀ t, IsMarkovKernel (P.memUpdate t)] :
    ∃ (f_init : I → Mem)
      (f_pol : ℕ → Mem → I → Action)
      (f_env : ℕ → Action → I → Obs)
      (f_upd : ℕ → (Mem × Action × Obs) → I → Mem),
      Measurable f_init ∧ volume.map f_init = P.initMem ∧
      (∀ t, Measurable (uncurry (f_pol t)) ∧ ∀ m, volume.map (f_pol t m) = P.policy t m) ∧
      (∀ t, Measurable (uncurry (f_env t)) ∧ ∀ a, volume.map (f_env t a) = P.env t a) ∧
      (∀ t, Measurable (uncurry (f_upd t)) ∧ ∀ s, volume.map (f_upd t s) = P.memUpdate t s) := by
  obtain ⟨f_init, hf_init, hmap_init⟩ := population_canonical P.initMem
  have hpol : ∀ t, ∃ f : Mem → I → Action, Measurable (uncurry f) ∧
      ∀ m, volume.map (f m) = P.policy t m :=
    fun t => task_canonical (P.policy t)
  choose f_pol hf_pol hmap_pol using hpol
  have henv : ∀ t, ∃ f : Action → I → Obs, Measurable (uncurry f) ∧
      ∀ a, volume.map (f a) = P.env t a :=
    fun t => task_canonical (P.env t)
  choose f_env hf_env hmap_env using henv
  have hupd : ∀ t, ∃ f : (Mem × Action × Obs) → I → Mem, Measurable (uncurry f) ∧
      ∀ s, volume.map (f s) = P.memUpdate t s :=
    fun t => task_canonical (P.memUpdate t)
  choose f_upd hf_upd hmap_upd using hupd
  exact ⟨f_init, f_pol, f_env, f_upd, hf_init, hmap_init,
    fun t => ⟨hf_pol t, hmap_pol t⟩,
    fun t => ⟨hf_env t, hmap_env t⟩,
    fun t => ⟨hf_upd t, hmap_upd t⟩⟩

/-- **PairedSetup canonical form**: both halves of a standard Borel `PairedSetup` share one
canonical world noise representation `(f_pop, g_task)` and admit simultaneous uniform-noise
sampling maps. -/
theorem pairedSetup_canonical {X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂ : Type*}
    [Zero T₁] [Zero T₂]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U₁] [MeasurableSpace U₂]
    [MeasurableSpace D₁] [MeasurableSpace D₂]
    [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace D₁] [Nonempty D₁]
    [StandardBorelSpace D₂] [Nonempty D₂]
    (p : PairedSetup X Y O Θ₁ U₁ T₁ D₁ Θ₂ U₂ T₂ D₂)
    [IsProbabilityMeasure p.left.world.population]
    [IsMarkovKernel p.left.world.task]
    [IsProbabilityMeasure p.left.sampling]
    [IsProbabilityMeasure p.right.sampling] :
    ∃ (f_pop : I → X) (g_task : X → I → Y) (h₁ : I → D₁) (h₂ : I → D₂),
      Measurable f_pop ∧ volume.map f_pop = p.left.world.population ∧
      Measurable (uncurry g_task) ∧ (∀ x, volume.map (g_task x) = p.left.world.task x) ∧
      Measurable h₁ ∧ volume.map h₁ = p.left.sampling ∧
      Measurable h₂ ∧ volume.map h₂ = p.right.sampling := by
  obtain ⟨f_pop, g_task, hf, hmap_f, hg, hmap_g⟩ := world_canonical p.left.world
  obtain ⟨h₁, hh₁, hmap₁⟩ := population_canonical p.left.sampling
  obtain ⟨h₂, hh₂, hmap₂⟩ := population_canonical p.right.sampling
  exact ⟨f_pop, g_task, h₁, h₂, hf, hmap_f, hg, hmap_g, hh₁, hmap₁, hh₂, hmap₂⟩

/-- Input population measure at index `i` of a `FamilySetup`. -/
def familyPopulationAt {ι : Type u} (F : FamilySetup ι) (i : ι) :
    @Measure (F.inSpace i) (F.instMeasIn i) :=
  letI := F.instZeroTime i
  letI := F.instMeasIn i
  letI := F.instMeasLabel i
  letI := F.instMeasState i
  letI := F.instMeasData i
  (F.setupAt i).world.population

/-- Task kernel at index `i` of a `FamilySetup`. -/
def familyTaskAt {ι : Type u} (F : FamilySetup ι) (i : ι) :
    @Kernel (F.inSpace i) (F.labelSpace i) (F.instMeasIn i) (F.instMeasLabel i) :=
  letI := F.instZeroTime i
  letI := F.instMeasIn i
  letI := F.instMeasLabel i
  letI := F.instMeasState i
  letI := F.instMeasData i
  (F.setupAt i).world.task

/-- Dataset sampling measure at index `i` of a `FamilySetup`. -/
def familySamplingAt {ι : Type u} (F : FamilySetup ι) (i : ι) :
    @Measure (F.dataSpace i) (F.instMeasData i) :=
  letI := F.instZeroTime i
  letI := F.instMeasIn i
  letI := F.instMeasLabel i
  letI := F.instMeasState i
  letI := F.instMeasData i
  (F.setupAt i).sampling

/-- **Index-dependent `FamilySetup` canonical form (`S2-GAP-1`)**: every index `i : ι` of a
standard Borel `FamilySetup` (even with index-varying input, label, and dataset spaces!) admits
simultaneous uniform-noise representations for `population`, `task`, and `sampling`. -/
theorem familySetup_canonical {ι : Type u} (F : FamilySetup ι)
    (hSB_in : ∀ i, @StandardBorelSpace (F.inSpace i) (F.instMeasIn i))
    (hNE_in : ∀ i, Nonempty (F.inSpace i))
    (hSB_lbl : ∀ i, @StandardBorelSpace (F.labelSpace i) (F.instMeasLabel i))
    (hNE_lbl : ∀ i, Nonempty (F.labelSpace i))
    (hSB_data : ∀ i, @StandardBorelSpace (F.dataSpace i) (F.instMeasData i))
    (hNE_data : ∀ i, Nonempty (F.dataSpace i))
    (hprob_pop : ∀ i, @IsProbabilityMeasure (F.inSpace i) (F.instMeasIn i)
      (familyPopulationAt F i))
    (hmarkov_task : ∀ i, @IsMarkovKernel (F.inSpace i) (F.labelSpace i)
      (F.instMeasIn i) (F.instMeasLabel i) (familyTaskAt F i))
    (hprob_samp : ∀ i, @IsProbabilityMeasure (F.dataSpace i) (F.instMeasData i)
      (familySamplingAt F i)) :
    ∃ (f_pop : ∀ i, I → F.inSpace i)
      (g_task : ∀ i, F.inSpace i → I → F.labelSpace i)
      (h_samp : ∀ i, I → F.dataSpace i),
      (∀ i, @Measurable I (F.inSpace i) inferInstance (F.instMeasIn i) (f_pop i) ∧
        @Measure.map I (F.inSpace i) inferInstance (F.instMeasIn i) (f_pop i) volume =
          familyPopulationAt F i) ∧
      (∀ i,
        @Measurable (F.inSpace i × I) (F.labelSpace i)
          (@Prod.instMeasurableSpace (F.inSpace i) I (F.instMeasIn i) inferInstance)
          (F.instMeasLabel i) (uncurry (g_task i)) ∧
        ∀ x, @Measure.map I (F.labelSpace i) inferInstance (F.instMeasLabel i)
          (g_task i x) volume = familyTaskAt F i x) ∧
      (∀ i, @Measurable I (F.dataSpace i) inferInstance (F.instMeasData i) (h_samp i) ∧
        @Measure.map I (F.dataSpace i) inferInstance (F.instMeasData i) (h_samp i) volume =
          familySamplingAt F i) := by
  have hpop : ∀ i, ∃ f : I → F.inSpace i,
      @Measurable I (F.inSpace i) inferInstance (F.instMeasIn i) f ∧
      @Measure.map I (F.inSpace i) inferInstance (F.instMeasIn i) f volume =
        familyPopulationAt F i := by
    intro i
    let _ := F.instMeasIn i
    have := hSB_in i
    have := hNE_in i
    have := hprob_pop i
    exact population_canonical (familyPopulationAt F i)
  choose f_pop hf_pop using hpop
  have htask : ∀ i, ∃ g : F.inSpace i → I → F.labelSpace i,
      @Measurable (F.inSpace i × I) (F.labelSpace i)
        (@Prod.instMeasurableSpace (F.inSpace i) I (F.instMeasIn i) inferInstance)
        (F.instMeasLabel i) (uncurry g) ∧
      ∀ x, @Measure.map I (F.labelSpace i) inferInstance (F.instMeasLabel i)
        (g x) volume = familyTaskAt F i x := by
    intro i
    let _ := F.instMeasIn i
    let _ := F.instMeasLabel i
    have := hSB_lbl i
    have := hNE_lbl i
    have := hmarkov_task i
    exact task_canonical (familyTaskAt F i)
  choose g_task hg_task using htask
  have hsamp : ∀ i, ∃ h : I → F.dataSpace i,
      @Measurable I (F.dataSpace i) inferInstance (F.instMeasData i) h ∧
      @Measure.map I (F.dataSpace i) inferInstance (F.instMeasData i) h volume =
        familySamplingAt F i := by
    intro i
    let _ := F.instMeasData i
    have := hSB_data i
    have := hNE_data i
    have := hprob_samp i
    exact population_canonical (familySamplingAt F i)
  choose h_samp hh_samp using hsamp
  exact ⟨f_pop, g_task, h_samp, hf_pop, hg_task, hh_samp⟩

end OpenTheory.Assumptions.World.Canonical
