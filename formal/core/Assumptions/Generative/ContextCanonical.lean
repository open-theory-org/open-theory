import Assumptions.Basic
import Assumptions.Canonical
import Assumptions.Generative.Contexts
import Models.Basic
import Models.Torch
import Models.Grammar.Feedforward
import Models.Exact.MLP
import Models.QuantizedMLP.Basic

/-! # Canonical Representation Completeness for L3 Contexts & Model Unification Bridges

Extends the fixed-`n` world-axis completeness proofs in `Assumptions.Basic`
(`exists_population_task`) and `Assumptions.Canonical` (`population_canonical`, `task_canonical`,
`sampling_canonical`, `sampling_noise_canonical`) across OpenTheory's sibling L3 deep-learning
context families (`Assumptions/Generative/Contexts.lean`):

1. **Measurable & Latent Generative Models (`genMeas_canonical`, `genLatent_canonical`):**
   Every standard Borel data law, generator law, latent prior, decoder kernel, and amortized
   encoder kernel admits exact measurable reparameterization from uniform noise on `[0, 1]`,
   and the marginal generated law `decoder θ ∘ₘ latentPrior` equals the pushforward of the
   product uniform law `volume.prod volume` under the composed noise map.
2. **Multi-Distribution / Group-DRO (`multiDist_canonical`):**
   Every group-indexed family of probability populations, Markov tasks, and dataset laws on
   standard Borel spaces admits group-wise canonical noise and sampling-chain representations.
3. **Autoregressive Sequence Rollouts (`seqRollout_canonical`, `seqRollout_noise_canonical`):**
   Every probability law `ρ : Measure (Fin (L + H) → V)` over sequences of length `L + H` on a
   standard Borel nonempty alphabet `V` disintegrates losslessly into a prompt law on `Fin L → V`
   followed by `H` causal next-token Markov kernels (and uniform-noise generators).
4. **Factored Interactive Learner–Environment Protocols (`adaptiveTrajectoryLaw`,
   `adaptive_noise_canonical`):**
   Every factored `(Mem, Action, Obs)` protocol generates a canonical probability trajectory law
   over any finite horizon `T`, and on standard Borel spaces its initialization, policy,
   environment, and memory-update kernels all admit exact uniform-noise representations.
5. **Paired Comparison & Filter-Indexed Scaling (`pairedContext_canonical`,
   `scaleContext_canonical`):**
   Simultaneous canonical representations for paired settings and index-wise `Filter` families.
6. **Model Unification Bridges:**
   Connects `Models.Grammar.Zoo.mlp`, `Models.Torch.MLP`, `Models.Exact.reluMLP`,
   `Models.QuantizedMLP.Arch`, and `Models.Basic.TwoLayerNet` semantically and by exact parameter
   count without duplicating downstream proofs.
-/

noncomputable section

universe u v

open MeasureTheory ProbabilityTheory Function Filter OpenTheory.Assumptions
open OpenTheory.Assumptions.Canonical
open scoped ENNReal unitInterval

namespace OpenTheory.Generative

/-! ## 1. Measurable & Latent Generative Context Completeness -/

/-- **Measurable generative canonical form**: on a standard Borel nonempty space `X`, every
probability data law and every parameterized probability generator law in a `GenMeasContext`
admits exact measurable pushforward maps from uniform noise on `[0, 1]`. -/
theorem genMeas_canonical {X Θ : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (ctx : GenMeasContext X Θ) [IsProbabilityMeasure ctx.dataLaw]
    [∀ θ, IsProbabilityMeasure (ctx.genLaw θ)] :
    ∃ (f_data : I → X) (f_gen : Θ → I → X),
      Measurable f_data ∧ volume.map f_data = ctx.dataLaw ∧
      (∀ θ, Measurable (f_gen θ) ∧ volume.map (f_gen θ) = ctx.genLaw θ) := by
  obtain ⟨f_data, hf_data, hmap_data⟩ := population_canonical ctx.dataLaw
  have hgen : ∀ θ, ∃ g : I → X, Measurable g ∧ volume.map g = ctx.genLaw θ :=
    fun θ => population_canonical (ctx.genLaw θ)
  choose f_gen hf_gen hmap_gen using hgen
  exact ⟨f_data, f_gen, hf_data, hmap_data, fun θ => ⟨hf_gen θ, hmap_gen θ⟩⟩

/-- **Latent-variable generative reparameterization completeness**: on standard Borel nonempty
`(X, Z)`, every `GenLatentContext` with probability latent prior and Markov decoders admits exact
measurable reparameterization maps `(z_map, dec_map)` from uniform noise on `[0, 1]` whose
composed pushforward `(volume.prod volume).map (fun p => dec_map θ (z_map p.1) p.2)` equals the
marginal generated law `ctx.marginalGen θ`. -/
theorem genLatent_reparam_marginal {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (ctx : GenLatentContext X Z Θ Φ)
    [IsProbabilityMeasure ctx.latentPrior]
    [∀ θ, IsMarkovKernel (ctx.decoder θ)] :
    ∃ (z_map : I → Z) (dec_map : Θ → Z → I → X),
      Measurable z_map ∧ volume.map z_map = ctx.latentPrior ∧
      (∀ θ, Measurable (uncurry (dec_map θ)) ∧
        (volume.prod volume).map (fun p : I × I => dec_map θ (z_map p.1) p.2) =
          ctx.marginalGen θ) := by
  obtain ⟨z_map, hz_map, hmap_z⟩ := population_canonical ctx.latentPrior
  have hdec : ∀ θ, ∃ d : Z → I → X, Measurable (uncurry d) ∧
      ∀ z, volume.map (d z) = ctx.decoder θ z :=
    fun θ => task_canonical (ctx.decoder θ)
  choose dec_map hdec_meas hdec_eq using hdec
  refine ⟨z_map, dec_map, hz_map, hmap_z, ?_⟩
  intro θ
  refine ⟨hdec_meas θ, ?_⟩
  ext s hs
  have hcomp_meas : Measurable (fun p : I × I => dec_map θ (z_map p.1) p.2) :=
    (hdec_meas θ).comp (hz_map.comp measurable_fst |>.prodMk measurable_snd)
  rw [Measure.map_apply hcomp_meas hs]
  unfold GenLatentContext.marginalGen
  rw [Measure.bind_apply hs (ctx.decoder θ).measurable.aemeasurable]
  rw [← hmap_z, lintegral_map (Kernel.measurable_coe (ctx.decoder θ) hs) hz_map]
  rw [Measure.prod_apply (hcomp_meas hs)]
  refine lintegral_congr fun u₁ => ?_
  rw [← hdec_eq θ (z_map u₁)]
  have hslice_meas : Measurable (dec_map θ (z_map u₁)) :=
    (hdec_meas θ).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hslice_meas hs]
  rfl

/-- **Latent-variable encoder canonical form**: on standard Borel nonempty `Z`, every Markov
amortized encoder family `ctx.encoder` admits exact measurable uniform-noise maps. -/
theorem genLatent_encoder_canonical {X Z Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (ctx : GenLatentContext X Z Θ Φ) [∀ φ, IsMarkovKernel (ctx.encoder φ)] :
    ∃ enc_map : Φ → X → I → Z,
      ∀ φ, Measurable (uncurry (enc_map φ)) ∧ ∀ x, volume.map (enc_map φ x) = ctx.encoder φ x := by
  have henc : ∀ φ, ∃ e : X → I → Z, Measurable (uncurry e) ∧
      ∀ x, volume.map (e x) = ctx.encoder φ x :=
    fun φ => task_canonical (ctx.encoder φ)
  choose enc_map henc_meas henc_eq using henc
  exact ⟨enc_map, fun φ => ⟨henc_meas φ, henc_eq φ⟩⟩

/-! ## 2. Multi-Distribution / Group-DRO Context Completeness -/

/-- **Multi-distribution canonical form**: on standard Borel nonempty `(X, Y)`, every group-indexed
family of probability populations, Markov tasks, and probability dataset laws admits simultaneous
group-wise uniform-noise maps and iterated Markov sampling chains with zero loss of generality. -/
theorem multiDist_canonical {G X Y O Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] {n : ℕ}
    (ctx : MultiDistContext G X Y O Θ n)
    [∀ g, IsProbabilityMeasure (ctx.populations g)]
    [∀ g, IsMarkovKernel (ctx.tasks g)]
    [∀ g, IsProbabilityMeasure (ctx.samplings g)] :
    ∃ (f_pop : G → I → X) (g_task : G → X → I → Y)
      (κ : G → Chain (X × Y) n),
      (∀ g, Measurable (f_pop g) ∧ volume.map (f_pop g) = ctx.populations g) ∧
      (∀ g, Measurable (uncurry (g_task g)) ∧ ∀ x, volume.map (g_task g x) = ctx.tasks g x) ∧
      (∀ g, (∀ i, IsMarkovKernel (κ g i)) ∧ chainLaw (κ g) = ctx.samplings g) := by
  have hpop : ∀ g, ∃ f : I → X, Measurable f ∧ volume.map f = ctx.populations g :=
    fun g => population_canonical (ctx.populations g)
  choose f_pop hf_pop hmap_pop using hpop
  have htask : ∀ g, ∃ gt : X → I → Y, Measurable (uncurry gt) ∧
      ∀ x, volume.map (gt x) = ctx.tasks g x :=
    fun g => task_canonical (ctx.tasks g)
  choose g_task hg_task hmap_task using htask
  have hsamp : ∀ g, ∃ c : Chain (X × Y) n, (∀ i, IsMarkovKernel (c i)) ∧
      chainLaw c = ctx.samplings g :=
    fun g => sampling_canonical (ctx.samplings g)
  choose κ hκ_markov hκ_eq using hsamp
  exact ⟨f_pop, g_task, κ,
    fun g => ⟨hf_pop g, hmap_pop g⟩,
    fun g => ⟨hg_task g, hmap_task g⟩,
    fun g => ⟨hκ_markov g, hκ_eq g⟩⟩

/-! ## 3. Autoregressive Sequence Rollout Completeness (`SeqContext`) -/

/-- A causal next-token kernel chain of horizon `H` starting from a prompt of length `L`. -/
abbrev SeqChain (V : Type*) [MeasurableSpace V] (L H : ℕ) :=
  (t : Fin H) → Kernel (Fin (L + t) → V) V

/-- Restrict a causal sequence chain of horizon `H + 1` to its first `H` rollout steps. -/
def SeqChain.init {V : Type*} [MeasurableSpace V] {L H : ℕ}
    (κ : SeqChain V L (H + 1)) : SeqChain V L H :=
  fun t => κ t.castSucc

instance {V : Type*} [MeasurableSpace V] {L H : ℕ}
    (κ : SeqChain V L (H + 1)) [h : ∀ t, IsMarkovKernel (κ t)] (t : Fin H) :
    IsMarkovKernel (κ.init t) :=
  h t.castSucc

/-- The joint sequence distribution over `Fin (L + H) → V` generated by drawing a prompt from
`prompt` and rolling out `H` causal next-token Markov kernels `κ`. -/
def seqRolloutLaw {V : Type*} [MeasurableSpace V] {L : ℕ} (prompt : Measure (Fin L → V)) :
    {H : ℕ} → SeqChain V L H → Measure (Fin (L + H) → V)
  | 0, _ => prompt
  | H + 1, κ =>
      ((seqRolloutLaw prompt κ.init) ⊗ₘ κ (Fin.last H)).map (snocPair (L + H))

@[simp]
theorem seqRolloutLaw_zero {V : Type*} [MeasurableSpace V] {L : ℕ}
    (prompt : Measure (Fin L → V)) (κ : SeqChain V L 0) :
    seqRolloutLaw prompt κ = prompt := rfl

theorem seqRolloutLaw_succ {V : Type*} [MeasurableSpace V] {L H : ℕ}
    (prompt : Measure (Fin L → V)) (κ : SeqChain V L (H + 1)) :
    seqRolloutLaw prompt κ =
      ((seqRolloutLaw prompt κ.init) ⊗ₘ κ (Fin.last H)).map (snocPair (L + H)) := rfl

/-- Rolling out Markov next-token kernels from a probability prompt yields a probability sequence
distribution over `Fin (L + H) → V`. -/
instance isProbabilityMeasure_seqRolloutLaw {V : Type*} [MeasurableSpace V] {L : ℕ}
    (prompt : Measure (Fin L → V)) [IsProbabilityMeasure prompt] :
    ∀ {H : ℕ} (κ : SeqChain V L H) [∀ t, IsMarkovKernel (κ t)],
      IsProbabilityMeasure (seqRolloutLaw prompt κ)
  | 0, _, _ => by rw [seqRolloutLaw_zero]; infer_instance
  | H + 1, κ, _ => by
      have := isProbabilityMeasure_seqRolloutLaw prompt κ.init
      rw [seqRolloutLaw_succ]
      infer_instance

/-- **Autoregressive sequence canonical completeness**: on a standard Borel nonempty token alphabet
`V`, EVERY probability sequence law `ρ : Measure (Fin (L + H) → V)` is losslessly generated by a
probability prompt law on `Fin L → V` followed by `H` causal next-token Markov kernels
(`seqRolloutLaw prompt κ = ρ`). -/
theorem seqRollout_canonical {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {L : ℕ} :
    ∀ {H : ℕ} (ρ : Measure (Fin (L + H) → V)) [IsProbabilityMeasure ρ],
      ∃ (prompt : Measure (Fin L → V)) (κ : SeqChain V L H),
        IsProbabilityMeasure prompt ∧ (∀ t, IsMarkovKernel (κ t)) ∧
        seqRolloutLaw prompt κ = ρ
  | 0, ρ, _ =>
      ⟨ρ, fun t => t.elim0, inferInstance, fun t => t.elim0, rfl⟩
  | H + 1, ρ, _ => by
      set μ := ρ.map (initLast (L + H))
      obtain ⟨prompt, κ', hprompt, hκ', hρ'⟩ := seqRollout_canonical (L := L) (H := H) μ.fst
      let κ : SeqChain V L (H + 1) :=
        Fin.lastCases (motive := fun t : Fin (H + 1) => Kernel (Fin (L + t) → V) V)
          μ.condKernel κ'
      have hinit : κ.init = κ' := by
        funext t
        simp [SeqChain.init, κ]
      have hlast : κ (Fin.last H) = μ.condKernel := by simp [κ]
      refine ⟨prompt, κ, hprompt, fun t => ?_, ?_⟩
      · induction t using Fin.lastCases with
        | last => rw [hlast]; infer_instance
        | cast j => simpa [κ] using hκ' j
      · rw [seqRolloutLaw_succ, hinit, hlast, hρ', Measure.disintegrate,
          Measure.map_map (by fun_prop) (by fun_prop)]
        conv_rhs => rw [← Measure.map_id (μ := ρ)]
        congr 1
        funext seq
        exact snocPair_initLast seq

/-- **Autoregressive sequence noise form**: every probability law on `Fin (L + H) → V` admits a
uniform-noise prompt generator and causal uniform-noise next-token generators at every step. -/
theorem seqRollout_noise_canonical {V : Type*} [MeasurableSpace V]
    [StandardBorelSpace V] [Nonempty V] {L H : ℕ}
    (ρ : Measure (Fin (L + H) → V)) [IsProbabilityMeasure ρ] :
    ∃ (prompt : Measure (Fin L → V)) (κ : SeqChain V L H)
      (f_prompt : I → Fin L → V)
      (g_next : (t : Fin H) → (Fin (L + t) → V) → I → V),
      IsProbabilityMeasure prompt ∧ (∀ t, IsMarkovKernel (κ t)) ∧
      seqRolloutLaw prompt κ = ρ ∧
      Measurable f_prompt ∧ volume.map f_prompt = prompt ∧
      (∀ t, Measurable (uncurry (g_next t)) ∧ ∀ p, volume.map (g_next t p) = κ t p) := by
  obtain ⟨prompt, κ, hprompt, hκ, hseq⟩ := seqRollout_canonical (L := L) (H := H) ρ
  obtain ⟨f_prompt, hf_prompt, hmap_prompt⟩ := population_canonical prompt
  have hstep : ∀ (t : Fin H), ∃ g : (Fin (L + t) → V) → I → V,
      Measurable (uncurry g) ∧ ∀ p, volume.map (g p) = κ t p :=
    fun t => task_canonical (κ t)
  choose g_next hg_meas hg_eq using hstep
  exact ⟨prompt, κ, f_prompt, g_next, hprompt, hκ, hseq, hf_prompt, hmap_prompt,
    fun t => ⟨hg_meas t, hg_eq t⟩⟩

/-! ## 4. Factored Adaptive Learner–Environment Trajectory & Canonical Form -/

/-- One interaction round kernel of an `AdaptiveFactoredContext`: given current memory `m`,
sample action `a ~ policy t m`, observation `o ~ env t a`, and next memory
`m' ~ memUpdate t (m, a, o)`. -/
def adaptiveRoundKernel {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs) (t : ℕ) :
    Kernel Mem (Action × Obs × Mem) :=
  let polEnv : Kernel Mem (Action × Obs) :=
    ctx.policy t ⊗ₖ ((ctx.env t).comap Prod.snd measurable_snd)
  let actObsMem : Kernel Mem ((Action × Obs) × Mem) :=
    polEnv ⊗ₖ ((ctx.memUpdate t).comap
      (fun p : Mem × (Action × Obs) => (p.1, p.2.1, p.2.2))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))))
  actObsMem.map (fun p => (p.1.1, p.1.2, p.2))

instance isMarkovKernel_adaptiveRoundKernel {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs) (t : ℕ)
    [IsMarkovKernel (ctx.policy t)]
    [IsMarkovKernel (ctx.env t)]
    [IsMarkovKernel (ctx.memUpdate t)] :
    IsMarkovKernel (adaptiveRoundKernel ctx t) := by
  unfold adaptiveRoundKernel
  dsimp only
  have h1 : IsMarkovKernel (ctx.policy t ⊗ₖ ((ctx.env t).comap Prod.snd measurable_snd)) :=
    inferInstance
  have h2 : IsMarkovKernel
      ((ctx.policy t ⊗ₖ ((ctx.env t).comap Prod.snd measurable_snd)) ⊗ₖ
        ((ctx.memUpdate t).comap
          (fun p : Mem × (Action × Obs) => (p.1, p.2.1, p.2.2))
          (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_snd))))) :=
    inferInstance
  exact Kernel.IsMarkovKernel.map _
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- The `T`-round joint interaction trajectory law on `Mem × (Fin T → Action × Obs × Mem)`
starting from `ctx.initMem` and tracking the current memory state cleanly at each step. -/
def adaptiveTrajectoryWithState {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs) :
    (T : ℕ) → Measure ((Mem × (Fin T → Action × Obs × Mem)) × Mem)
  | 0 =>
      ctx.initMem.map (fun m₀ => ((m₀, Fin.elim0), m₀))
  | T + 1 =>
      ((adaptiveTrajectoryWithState ctx T) ⊗ₘ
        ((adaptiveRoundKernel ctx T).comap Prod.snd measurable_snd)).map
          (fun p => ((p.1.1.1, snocPair T (p.1.1.2, p.2)), p.2.2.2))

/-- The `T`-round interaction trajectory law on `Mem × (Fin T → Action × Obs × Mem)`. -/
def adaptiveTrajectoryLaw {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs) (T : ℕ) :
    Measure (Mem × (Fin T → Action × Obs × Mem)) :=
  (adaptiveTrajectoryWithState ctx T).map Prod.fst

instance isProbabilityMeasure_adaptiveTrajectoryWithState {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs)
    [IsProbabilityMeasure ctx.initMem]
    [∀ t, IsMarkovKernel (ctx.policy t)]
    [∀ t, IsMarkovKernel (ctx.env t)]
    [∀ t, IsMarkovKernel (ctx.memUpdate t)] :
    ∀ T : ℕ, IsProbabilityMeasure (adaptiveTrajectoryWithState ctx T)
  | 0 => by
      unfold adaptiveTrajectoryWithState
      have hmeas : Measurable (fun m₀ : Mem => ((m₀, (Fin.elim0 : Fin 0 → Action × Obs × Mem)), m₀)) :=
        (measurable_id.prodMk measurable_const).prodMk measurable_id
      exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  | T + 1 => by
      have := isProbabilityMeasure_adaptiveTrajectoryWithState ctx T
      unfold adaptiveTrajectoryWithState
      have hmeas : Measurable
          (fun p : ((Mem × (Fin T → Action × Obs × Mem)) × Mem) × (Action × Obs × Mem) =>
            ((p.1.1.1, snocPair T (p.1.1.2, p.2)), p.2.2.2)) :=
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snocPair (Z := Action × Obs × Mem) (n := T)).comp
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Every factored interactive protocol with probability initial memory and Markov policy,
environment, and memory-update kernels induces a genuine probability trajectory law over any
finite horizon `T`. -/
instance isProbabilityMeasure_adaptiveTrajectoryLaw {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs)
    [IsProbabilityMeasure ctx.initMem]
    [∀ t, IsMarkovKernel (ctx.policy t)]
    [∀ t, IsMarkovKernel (ctx.env t)]
    [∀ t, IsMarkovKernel (ctx.memUpdate t)] (T : ℕ) :
    IsProbabilityMeasure (adaptiveTrajectoryLaw ctx T) := by
  unfold adaptiveTrajectoryLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- **Factored interactive protocol noise completeness**: on standard Borel nonempty
`(Mem, Action, Obs)`, every factored learner–environment protocol admits exact measurable
uniform-noise representations for initial memory, policy, environment, and memory updates at every
round `t`. -/
theorem adaptive_noise_canonical {Mem Action Obs : Type*}
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]
    [StandardBorelSpace Mem] [Nonempty Mem]
    [StandardBorelSpace Action] [Nonempty Action]
    [StandardBorelSpace Obs] [Nonempty Obs]
    (ctx : AdaptiveFactoredContext Mem Action Obs)
    [IsProbabilityMeasure ctx.initMem]
    [∀ t, IsMarkovKernel (ctx.policy t)]
    [∀ t, IsMarkovKernel (ctx.env t)]
    [∀ t, IsMarkovKernel (ctx.memUpdate t)] :
    ∃ (f_init : I → Mem)
      (f_pol : ℕ → Mem → I → Action)
      (f_env : ℕ → Action → I → Obs)
      (f_upd : ℕ → (Mem × Action × Obs) → I → Mem),
      Measurable f_init ∧ volume.map f_init = ctx.initMem ∧
      (∀ t, Measurable (uncurry (f_pol t)) ∧ ∀ m, volume.map (f_pol t m) = ctx.policy t m) ∧
      (∀ t, Measurable (uncurry (f_env t)) ∧ ∀ a, volume.map (f_env t a) = ctx.env t a) ∧
      (∀ t, Measurable (uncurry (f_upd t)) ∧ ∀ s, volume.map (f_upd t s) = ctx.memUpdate t s) := by
  obtain ⟨f_init, hf_init, hmap_init⟩ := population_canonical ctx.initMem
  have hpol : ∀ t, ∃ f : Mem → I → Action, Measurable (uncurry f) ∧
      ∀ m, volume.map (f m) = ctx.policy t m :=
    fun t => task_canonical (ctx.policy t)
  choose f_pol hf_pol hmap_pol using hpol
  have henv : ∀ t, ∃ f : Action → I → Obs, Measurable (uncurry f) ∧
      ∀ a, volume.map (f a) = ctx.env t a :=
    fun t => task_canonical (ctx.env t)
  choose f_env hf_env hmap_env using henv
  have hupd : ∀ t, ∃ f : (Mem × Action × Obs) → I → Mem, Measurable (uncurry f) ∧
      ∀ s, volume.map (f s) = ctx.memUpdate t s :=
    fun t => task_canonical (ctx.memUpdate t)
  choose f_upd hf_upd hmap_upd using hupd
  exact ⟨f_init, f_pol, f_env, f_upd, hf_init, hmap_init,
    fun t => ⟨hf_pol t, hmap_pol t⟩,
    fun t => ⟨hf_env t, hmap_env t⟩,
    fun t => ⟨hf_upd t, hmap_upd t⟩⟩

/-! ## 5. Paired & Filter-Indexed Scaling Context Completeness -/

/-- **Paired comparison canonical form**: both halves of a standard Borel `PairedContext` share
one canonical population/task noise representation and admit simultaneous sampling chains of
their respective sizes `n₁` and `n₂`. -/
theorem pairedContext_canonical {X Y O Θ₁ U₁ Θ₂ U₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U₁] [MeasurableSpace U₂]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    {n₁ n₂ : ℕ} (ctx : PairedContext X Y O Θ₁ U₁ Θ₂ U₂ n₁ n₂)
    [IsProbabilityMeasure ctx.population]
    [IsMarkovKernel ctx.task]
    [IsProbabilityMeasure ctx.sampling₁]
    [IsProbabilityMeasure ctx.sampling₂] :
    ∃ (f_pop : I → X) (g_task : X → I → Y)
      (κ₁ : Chain (X × Y) n₁) (κ₂ : Chain (X × Y) n₂),
      Measurable f_pop ∧ volume.map f_pop = ctx.population ∧
      Measurable (uncurry g_task) ∧ (∀ x, volume.map (g_task x) = ctx.task x) ∧
      (∀ i, IsMarkovKernel (κ₁ i)) ∧ chainLaw κ₁ = ctx.sampling₁ ∧
      (∀ i, IsMarkovKernel (κ₂ i)) ∧ chainLaw κ₂ = ctx.sampling₂ := by
  obtain ⟨f_pop, hf_pop, hmap_pop⟩ := population_canonical ctx.population
  obtain ⟨g_task, hg_task, hmap_task⟩ := task_canonical ctx.task
  obtain ⟨κ₁, hκ₁, heq₁⟩ := sampling_canonical ctx.sampling₁
  obtain ⟨κ₂, hκ₂, heq₂⟩ := sampling_canonical ctx.sampling₂
  exact ⟨f_pop, g_task, κ₁, κ₂, hf_pop, hmap_pop, hg_task, hmap_task, hκ₁, heq₁, hκ₂, heq₂⟩

/-- Input population measure at scaling index `i`. -/
def ScaleContext.populationAt {ι : Type u} {X Y O : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : ScaleContext ι X Y O) (i : ι) : Measure X :=
  letI := ctx.instMeasState i
  (ctx.setting i).population

/-- Conditional task kernel at scaling index `i`. -/
def ScaleContext.taskAt {ι : Type u} {X Y O : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : ScaleContext ι X Y O) (i : ι) : Kernel X Y :=
  letI := ctx.instMeasState i
  (ctx.setting i).task

/-- Dataset sampling measure at scaling index `i`. -/
def ScaleContext.samplingAt {ι : Type u} {X Y O : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ctx : ScaleContext ι X Y O) (i : ι) : Measure (Fin (ctx.sampleSize i) → X × Y) :=
  letI := ctx.instMeasState i
  (ctx.setting i).sampling

/-- **Filter-indexed scaling family canonical form**: every index `i : ι` of a standard Borel
`ScaleContext` with probability populations, Markov tasks, and probability samplings admits
exact uniform-noise population/task maps and a canonical sampling chain of length `sampleSize i`. -/
theorem scaleContext_canonical {ι : Type u} {X Y O : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (ctx : ScaleContext ι X Y O)
    (hpop_prob : ∀ i, IsProbabilityMeasure (ctx.populationAt i))
    (htask_markov : ∀ i, IsMarkovKernel (ctx.taskAt i))
    (hsamp_prob : ∀ i, IsProbabilityMeasure (ctx.samplingAt i)) :
    ∃ (f_pop : ι → I → X) (g_task : ι → X → I → Y)
      (κ : ∀ i, Chain (X × Y) (ctx.sampleSize i)),
      (∀ i, Measurable (f_pop i) ∧ volume.map (f_pop i) = ctx.populationAt i) ∧
      (∀ i, Measurable (uncurry (g_task i)) ∧
        ∀ x, volume.map (g_task i x) = ctx.taskAt i x) ∧
      (∀ i, (∀ j, IsMarkovKernel (κ i j)) ∧ chainLaw (κ i) = ctx.samplingAt i) := by
  have hpop : ∀ i, ∃ f : I → X, Measurable f ∧ volume.map f = ctx.populationAt i := by
    intro i
    have := hpop_prob i
    exact population_canonical (ctx.populationAt i)
  choose f_pop hf_pop hmap_pop using hpop
  have htask : ∀ i, ∃ g : X → I → Y, Measurable (uncurry g) ∧
      ∀ x, volume.map (g x) = ctx.taskAt i x := by
    intro i
    have := htask_markov i
    exact task_canonical (ctx.taskAt i)
  choose g_task hg_task hmap_task using htask
  have hsamp : ∀ i, ∃ c : Chain (X × Y) (ctx.sampleSize i),
      (∀ j, IsMarkovKernel (c j)) ∧ chainLaw c = ctx.samplingAt i := by
    intro i
    have := hsamp_prob i
    exact sampling_canonical (ctx.samplingAt i)
  choose κ hκ_markov hκ_eq using hsamp
  exact ⟨f_pop, g_task, κ,
    fun i => ⟨hf_pop i, hmap_pop i⟩,
    fun i => ⟨hg_task i, hmap_task i⟩,
    fun i => ⟨hκ_markov i, hκ_eq i⟩⟩

/-! ## 6. Unified Model Representation Bridges (`Grammar.Arch` ↔ `Torch.MLP` ↔ `Exact` ↔ `QuantizedMLP` ↔ `TwoLayerNet`) -/

/-- Exact parameter-count equivalence between `OpenTheory.QuantizedMLP.Arch` and the TorchLean /
`Models.Grammar.Zoo.mlp` parameter ABI (`NN.GraphSpec.Models.mlpParams`). -/
theorem grammar_mlp_numParams_eq_quantizedMLP (a : OpenTheory.QuantizedMLP.Arch) :
    OpenTheory.Grammar.Arch.numParams
      (NN.GraphSpec.Models.mlpParams a.inputs a.hidden a.classes) = a.parameterCount := by
  simp only [OpenTheory.Grammar.Arch.numParams, OpenTheory.Grammar.ParamMap.numParams,
    NN.GraphSpec.Models.mlpParams, OpenTheory.QuantizedMLP.Arch.parameterCount,
    TorchLean.Shape.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Convert exact integer linear-layer parameters `(θ₁, θ₂)` of `Exact.reluMLP d [m] o` into a
real-valued `OpenTheory.Torch.MLP d m o`. -/
def exactMLPToTorchMLP (d m o : ℕ) (θ₁ θ₂ : OpenTheory.Exact.LinearParams) :
    OpenTheory.Torch.MLP d m o where
  first :=
    { weights := TorchLean.Tensor.dim fun i : Fin m => OpenTheory.Exact.vec d (θ₁.1.getD i [])
      bias := OpenTheory.Exact.vec m θ₁.2 }
  second :=
    { weights := TorchLean.Tensor.dim fun i : Fin o => OpenTheory.Exact.vec m (θ₂.1.getD i [])
      bias := OpenTheory.Exact.vec o θ₂.2 }

/-- **Unified 3-way MLP semantic equivalence**: for every integer-weighted single-hidden-layer ReLU
MLP `θ = ((θ₁, ()), θ₂)` and every real input `x : Tensor ℝ [d]`, `Exact.reluMLP d [m] o`,
`Models.Grammar.Zoo.mlp d m o`, and `OpenTheory.Torch.MLP.forward` compute the exact same real
output tensor. -/
theorem exactReluMLP_eq_grammar_and_torch_mlp (d m o : ℕ)
    (θ₁ θ₂ : OpenTheory.Exact.LinearParams) (x : TorchLean.Tensor ℝ [d]) :
    (OpenTheory.Exact.reluMLP d [m] o).eval ((θ₁, ()), θ₂) x =
      (OpenTheory.Grammar.Zoo.mlp d m o).apply
        (OpenTheory.Grammar.Zoo.torchMlpParams (exactMLPToTorchMLP d m o θ₁ θ₂)) x ∧
    (OpenTheory.Exact.reluMLP d [m] o).eval ((θ₁, ()), θ₂) x =
      (exactMLPToTorchMLP d m o θ₁ θ₂).forward x := by
  have hEq :
      (OpenTheory.Exact.reluMLP d [m] o).eval ((θ₁, ()), θ₂) x =
        (exactMLPToTorchMLP d m o θ₁ θ₂).forward x := by
    rfl
  exact ⟨hEq.trans (OpenTheory.Grammar.Zoo.mlp_torch_eq _ x).symm, hEq⟩

/-- **Smooth `TwoLayerNet` ↔ TorchLean semantic bridge**: every `OpenTheory.TwoLayerNet d m`
computes the exact same scalar prediction as `OpenTheory.Torch.legacyForward`. -/
theorem twoLayerNet_eq_torch_legacyForward {d m : ℕ} (net : OpenTheory.TwoLayerNet d m)
    (x : Fin d → ℝ) :
    TorchLean.Tensor.getScalar (OpenTheory.Torch.legacyForward net (OpenTheory.Torch.vector x)) 0 =
      net.forward x :=
  OpenTheory.Torch.legacy_correspondence net x

end OpenTheory.Generative
