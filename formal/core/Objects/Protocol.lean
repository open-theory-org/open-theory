import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import StatLean.StatisticalLearning.Core.Defs

/-! # World Views, Oracle Protocols, and Data-Interaction Protocols

Layer 2 (`Objects.Protocol`) formalization of the world and data-access layer:
* `World X Y` (population `P_X` + conditional task kernel `κ : Kernel X Y`) with lossless
  disintegration (`World.exists_population_task`), unconditional generative embedding
  (`World.ofLaw`, `World.ofLaw_snd`), latent-variable generative world (`World.Latent`),
  autoregressive sequence chains (`World.SeqChain`, `World.seqRolloutLaw`,
  `World.seqRollout_canonical`), decoding mode (`World.DecodeMode`), two-level meta-ICL world
  (`World.MetaICL`, `World.MetaICL.metaPromptLaw`), continuous few-shot QKV ICL
  (`World.FewShotQKV`), metric generative world (`World.MetricGen`), and score/diffusion world
  (`World.DiffGen`);
* `GaussianMatrixProtocol` (`Ĉ_n = W₀ + n^{-1/2} Φ(x)` with `x ~ stdGaussian G`);
* `SQOracle` and `CSQOracle` (`UnitVariance`, `ValidAnswer`, `zero_valid_of_small_corr`);
* Unified sampling & interaction protocols: `BatchSampling`, `StreamSampling` (`Stream.*` with
  `prefix_iid_eq` and `ofKernels_const`), `RandomSizeSampling` (`RandomSize.*` with
  `sizeLaw_ofFixed` and `sizeLaw_ofStoppingTime`, using `Sigma` for parser safety),
  `StoppedStream`, and factored `InteractiveProtocol` (finite-horizon `trajLaw` +
  `trajLaw_isProbabilityMeasure`, and infinite-horizon `obsStream` +
  `obsStream_eq_ofKernels_of_nonAdaptive`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace OpenTheory.Objects

/-! ## Sequence & Projective-Limit Helpers -/

section Helpers

/-- Append one element to a length-`n` tuple: `(d, z) ↦ Fin.snoc d z`. -/
def snocPair {Z : Type*} (n : ℕ) (p : (Fin n → Z) × Z) : Fin (n + 1) → Z :=
  Fin.snoc (α := fun _ => Z) p.1 p.2

@[fun_prop]
theorem measurable_snocPair {Z : Type*} [MeasurableSpace Z] (n : ℕ) :
    Measurable (snocPair (Z := Z) n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [snocPair, Fin.snoc_last]; fun_prop
  | cast j => simp only [snocPair, Fin.snoc_castSucc]; fun_prop

/-- Split a length-`(n + 1)` tuple into its prefix of length `n` and last entry. -/
def initLast {Z : Type*} (n : ℕ) (d : Fin (n + 1) → Z) : (Fin n → Z) × Z :=
  (Fin.init d, d (Fin.last n))

@[fun_prop]
theorem measurable_initLast {Z : Type*} [MeasurableSpace Z] (n : ℕ) :
    Measurable (initLast (Z := Z) n) :=
  (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem snocPair_initLast {Z : Type*} {n : ℕ} (d : Fin (n + 1) → Z) :
    snocPair n (initLast n d) = d :=
  Fin.snoc_init_self d

theorem initLast_snocPair {Z : Type*} {n : ℕ} (p : (Fin n → Z) × Z) :
    initLast n (snocPair n p) = p := by
  cases p with
  | mk d z =>
    unfold initLast snocPair
    ext i
    · simp [Fin.init]
    · simp

/-- Measurable equivalence splitting `Fin (n + 1) → Z` into `(Fin n → Z) × Z`. -/
def snocEquiv {Z : Type*} [MeasurableSpace Z] (n : ℕ) :
    ((Fin n → Z) × Z) ≃ᵐ (Fin (n + 1) → Z) where
  toFun := snocPair n
  invFun := initLast n
  left_inv := initLast_snocPair
  right_inv := snocPair_initLast
  measurable_toFun := measurable_snocPair n
  measurable_invFun := measurable_initLast n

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

/-! ## The Ambient World and Structured World Views -/

/-- The ambient World: input population `P_X` and conditional task kernel `κ : Kernel X Y`.
By `World.exists_population_task` (Mathlib disintegration), this loses zero generality for any
finite law on `X × Y` with `StandardBorelSpace Y` and `Nonempty Y`. -/
structure World (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  population : Measure X
  task : Kernel X Y

namespace World

/-- Joint one-example data law `P_X ⊗ₘ κ`. -/
def dataLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (w : World X Y) : Measure (X × Y) :=
  w.population ⊗ₘ w.task

instance isProbabilityMeasure_dataLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (w : World X Y) [IsProbabilityMeasure w.population] [IsMarkovKernel w.task] :
    IsProbabilityMeasure w.dataLaw := by
  unfold dataLaw
  infer_instance

/-- Disintegration completeness: every finite law on `X × Y` with `StandardBorelSpace Y` and
`Nonempty Y` arises as `w.dataLaw` for a `World X Y` with a Markov task kernel. -/
theorem exists_population_task {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] :
    ∃ w : World X Y, IsMarkovKernel w.task ∧ w.dataLaw = ρ :=
  ⟨⟨ρ.fst, ρ.condKernel⟩, inferInstance, ρ.disintegrate ρ.condKernel⟩

/-- Unconditional generative modeling embeds losslessly via `X = Unit`. -/
def ofLaw {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) : World Unit Y where
  population := Measure.dirac ()
  task := Kernel.const Unit ρ

/-- Recovering `ρ` as the second marginal of `(World.ofLaw ρ).dataLaw`. -/
theorem ofLaw_snd {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    (ofLaw ρ).dataLaw.snd = ρ :=
  Measure.snd_dirac_unit_compProd_const ρ

/-- Latent-variable generative world (VAEs, normalizing flows, latent diffusion). -/
structure Latent (X Z : Type*) [MeasurableSpace X] [MeasurableSpace Z] where
  dataLaw : Measure X
  latentPrior : Measure Z

/-- Autoregressive sequence world with prompt length `L` and rollout horizon `H`. -/
abbrev SeqChain (V : Type*) [MeasurableSpace V] (L H : ℕ) :=
  (t : Fin H) → Kernel (Fin (L + t) → V) V

/-- Restrict a causal sequence chain of horizon `H + 1` to its first `H` rollout steps. -/
def SeqChain.init {V : Type*} [MeasurableSpace V] {L H : ℕ}
    (κ : SeqChain V L (H + 1)) : SeqChain V L H :=
  fun t => κ t.castSucc

instance isMarkovKernel_seqChain_init {V : Type*} [MeasurableSpace V] {L H : ℕ}
    (κ : SeqChain V L (H + 1)) [h : ∀ t, IsMarkovKernel (κ t)] (t : Fin H) :
    IsMarkovKernel (κ.init t) :=
  h t.castSucc

/-- Joint sequence distribution on `Fin (L + H) → V` generated by a prompt law followed by `H`
causal next-token Markov kernels. -/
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

instance isProbabilityMeasure_seqRolloutLaw {V : Type*} [MeasurableSpace V] {L : ℕ}
    (prompt : Measure (Fin L → V)) [IsProbabilityMeasure prompt] :
    ∀ {H : ℕ} (κ : SeqChain V L H) [∀ t, IsMarkovKernel (κ t)],
      IsProbabilityMeasure (seqRolloutLaw prompt κ)
  | 0, _, _ => by rw [seqRolloutLaw_zero]; infer_instance
  | H + 1, κ, _ => by
      have := isProbabilityMeasure_seqRolloutLaw prompt κ.init
      rw [seqRolloutLaw_succ]
      infer_instance

/-- Autoregressive sequence canonical completeness: every probability sequence law on
`Fin (L + H) → V` over a standard Borel nonempty alphabet `V` disintegrates losslessly into a
prompt law followed by a Markov `SeqChain V L H`. -/
theorem seqRollout_canonical {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {L : ℕ} :
    ∀ {H : ℕ} (ρ : Measure (Fin (L + H) → V)) [IsProbabilityMeasure ρ],
      ∃ (prompt : Measure (Fin L → V)) (κ : SeqChain V L H),
        IsProbabilityMeasure prompt ∧ (∀ t, IsMarkovKernel (κ t)) ∧
        seqRolloutLaw prompt κ = ρ := by
  intro H
  induction H with
  | zero =>
      intro ρ _
      exact ⟨ρ, fun t => t.elim0, inferInstance, fun t => t.elim0, rfl⟩
  | succ H ih =>
      intro ρ _
      set μ := ρ.map (initLast (L + H))
      obtain ⟨prompt, κ', hprompt, hκ', hρ'⟩ := ih μ.fst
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

/-- Autoregressive decoding regime: teacher-forcing vs. closed-loop rollout. -/
inductive DecodeMode
  | teacherForcing
  | closedLoop
  deriving DecidableEq, Repr

/-- Two-level in-context learning meta-world (`S2-GAP-6`). -/
structure MetaICL (TaskParam V : Type*) [MeasurableSpace TaskParam] [MeasurableSpace V]
    (L H : ℕ) where
  metaTaskLaw : Measure TaskParam
  taskPrompt : Kernel TaskParam (Fin L → V)
  taskNextToken : TaskParam → SeqChain V L H

/-- Induced marginal prompt law `taskPrompt ∘ₘ metaTaskLaw` of a `MetaICL` world (enabling
composition with `BatchSetup` and `CoupledSetup` for replace-one meta-task stability). -/
def MetaICL.metaPromptLaw {TaskParam V : Type*} [MeasurableSpace TaskParam]
    [MeasurableSpace V] {L H : ℕ} (m : MetaICL TaskParam V L H) : Measure (Fin L → V) :=
  m.taskPrompt ∘ₘ m.metaTaskLaw

instance MetaICL.isProbabilityMeasure_metaPromptLaw {TaskParam V : Type*}
    [MeasurableSpace TaskParam] [MeasurableSpace V] {L H : ℕ}
    (m : MetaICL TaskParam V L H)
    [IsProbabilityMeasure m.metaTaskLaw] [IsMarkovKernel m.taskPrompt] :
    IsProbabilityMeasure m.metaPromptLaw := by
  unfold MetaICL.metaPromptLaw
  infer_instance

/-- Task-conditioned full rollout sequence law of length `L + H` under task parameter `τ`. -/
def MetaICL.taskRolloutLaw {TaskParam V : Type*} [MeasurableSpace TaskParam]
    [MeasurableSpace V] {L H : ℕ} (m : MetaICL TaskParam V L H) (τ : TaskParam) :
    Measure (Fin (L + H) → V) :=
  seqRolloutLaw (m.taskPrompt τ) (m.taskNextToken τ)

/-- Embed a `MetaICL` meta-prompt distribution together with a prediction target kernel into a
standard `World (Fin L → V) Y`. -/
def MetaICL.toWorld {TaskParam V Y : Type*} [MeasurableSpace TaskParam]
    [MeasurableSpace V] [MeasurableSpace Y] {L H : ℕ}
    (m : MetaICL TaskParam V L H) (target : Kernel (Fin L → V) Y) :
    World (Fin L → V) Y where
  population := m.metaPromptLaw
  task := target

/-- Continuous `(keys, vals, mask, query) → target` few-shot ICL world (`S2-GAP-6`, grounding
in-context retrieval and linear-attention ICL). -/
structure FewShotQKV (KVal VVal QVal Y : Type*)
    [MeasurableSpace KVal] [MeasurableSpace VVal] [MeasurableSpace QVal] [MeasurableSpace Y]
    (N : ℕ) where
  promptLaw : Measure ((Fin N → KVal) × (Fin N → VVal) × (Fin N → Bool) × QVal)
  targetKernel : Kernel ((Fin N → KVal) × (Fin N → VVal) × (Fin N → Bool) × QVal) Y

/-- Canonical conversion from `FewShotQKV` into `World`. -/
def FewShotQKV.toWorld {KVal VVal QVal Y : Type*}
    [MeasurableSpace KVal] [MeasurableSpace VVal] [MeasurableSpace QVal] [MeasurableSpace Y]
    {N : ℕ} (w : FewShotQKV KVal VVal QVal Y N) :
    World ((Fin N → KVal) × (Fin N → VVal) × (Fin N → Bool) × QVal) Y where
  population := w.promptLaw
  task := w.targetKernel

/-- Metric + Borel generative modeling world (`Δ_metric ∨_Borel Δ_prob`, unlocking `W₁`/`W₂`
without injecting metric structure on bare `World` — `S2-GAP-6`). -/
structure MetricGen (X Θ : Type*)
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X] where
  dataLaw : Measure X
  genLaw : Θ → Measure X

/-- Score-based / diffusion generative modeling world (`S2-GAP-6`). -/
structure DiffGen (E Θ : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    extends MetricGen E Θ where
  forwardSemigroup : ℝ → Kernel E E
  scoreNet : Θ → ℝ → E → E
  trueScore : ℝ → E → E
  timeWeight : ℝ → ℝ≥0∞
  horizon : ℝ

end World

/-! ## Gaussian Matrix Sufficient-Statistic Protocol (`S2-GAP-6`) -/

/-- Gaussian matrix sufficient-statistic observation protocol (`S2-GAP-6`):
`Ĉ_n = W₀ + n^{-1/2} Φ(x)` with `x ~ ProbabilityTheory.stdGaussian G`. -/
structure GaussianMatrixProtocol (E F G : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] where
  signal : E →ₗ[ℝ] F
  noiseMap : G →ₗ[ℝ] (E →ₗ[ℝ] F)

namespace GaussianMatrixProtocol

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- Observed noisy operator `Ĉ_n(x) = W₀ + n^{-1/2} Φ(x)`. -/
def obsOp (p : GaussianMatrixProtocol E F G) (n : ℕ) (x : G) : E →ₗ[ℝ] F :=
  p.signal + (Real.sqrt n)⁻¹ • p.noiseMap x

/-- Underlying standard Gaussian noise measure `stdGaussian G`. -/
def noiseLaw (_p : GaussianMatrixProtocol E F G) : Measure G :=
  ProbabilityTheory.stdGaussian G

instance isProbabilityMeasure_noiseLaw (p : GaussianMatrixProtocol E F G) :
    IsProbabilityMeasure p.noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- Pushforward law of the observed noisy operator on a measurable operator space. -/
def obsLaw [MeasurableSpace (E →ₗ[ℝ] F)] (p : GaussianMatrixProtocol E F G) (n : ℕ) :
    Measure (E →ₗ[ℝ] F) :=
  p.noiseLaw.map (p.obsOp n)

@[simp]
theorem obsOp_zero_noise (p : GaussianMatrixProtocol E F G) (n : ℕ) :
    p.obsOp n 0 = p.signal := by
  simp [obsOp]

end GaussianMatrixProtocol

/-! ## Statistical Query (`SQ`) & Correlational Statistical Query (`CSQ`) Oracles (`S2-GAP-7`) -/

/-- Statistical Query (SQ) oracle protocol (`S2-GAP-7`). -/
structure SQOracle (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  queryBudget : ℕ
  tolerance : ℝ
  htol : 0 < tolerance
  admissibleQuery : (X × Y → ℝ) → Prop

/-- Valid response `ans` to an SQ query `φ` under data law `ρ`. -/
def SQOracle.ValidAnswer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (o : SQOracle X Y) (ρ : Measure (X × Y)) (φ : X × Y → ℝ) (ans : ℝ) : Prop :=
  o.admissibleQuery φ ∧ |ans - ∫ z, φ z ∂ρ| ≤ o.tolerance

theorem SQOracle.expectation_valid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (o : SQOracle X Y) (ρ : Measure (X × Y)) {φ : X × Y → ℝ} (hadm : o.admissibleQuery φ) :
    o.ValidAnswer ρ φ (∫ z, φ z ∂ρ) :=
  ⟨hadm, by simpa using le_of_lt o.htol⟩

/-- Correlational Statistical Query (CSQ) oracle protocol (`S2-GAP-7`). -/
structure CSQOracle (X : Type*) [MeasurableSpace X] where
  queryBudget : ℕ
  tolerance : ℝ
  htol : 0 < tolerance

/-- `L²(P)` unit-variance normalization predicate on CSQ query functions. -/
def CSQOracle.UnitVariance {X : Type*} [MeasurableSpace X]
    (P : Measure X) (φ : X → ℝ) : Prop :=
  ∫ x, (φ x) ^ 2 ∂P ≤ 1

/-- Valid response `ans` to a CSQ query `φ` against target `f` under input population `P`. -/
def CSQOracle.ValidAnswer {X : Type*} [MeasurableSpace X]
    (o : CSQOracle X) (P : Measure X) (f φ : X → ℝ) (ans : ℝ) : Prop :=
  CSQOracle.UnitVariance P φ ∧ |ans - ∫ x, φ x * f x ∂P| ≤ o.tolerance

/-- Zero response is a valid CSQ answer whenever `|⟨φ, f⟩_{L²(P)}| ≤ tolerance`. -/
theorem CSQOracle.zero_valid_of_le_corr {X : Type*} [MeasurableSpace X]
    (o : CSQOracle X) (P : Measure X) (f φ : X → ℝ)
    (hunit : CSQOracle.UnitVariance P φ) (hcorr : |∫ x, φ x * f x ∂P| ≤ o.tolerance) :
    o.ValidAnswer P f φ 0 := by
  refine ⟨hunit, ?_⟩
  simpa [zero_sub, abs_neg] using hcorr

/-- Zero response is a valid CSQ answer whenever true correlation is strictly below `tolerance`. -/
theorem CSQOracle.zero_valid_of_small_corr {X : Type*} [MeasurableSpace X]
    (o : CSQOracle X) (P : Measure X) (f φ : X → ℝ)
    (hunit : CSQOracle.UnitVariance P φ) (hcorr : |∫ x, φ x * f x ∂P| < o.tolerance) :
    o.ValidAnswer P f φ 0 :=
  o.zero_valid_of_le_corr P f φ hunit (le_of_lt hcorr)

/-! ## Data Protocols: Batch, Stream, Random-Size, Stopped Stream -/

/-- Fixed-size batch data protocol: `D = Fin n → X × Y`. -/
abbrev BatchSampling (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) :=
  Measure (Fin n → X × Y)

/-- Infinite stochastic stream protocol: `D = ℕ → X × Y`. -/
abbrev StreamSampling (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :=
  Measure (ℕ → X × Y)

/-- Random sample-size protocol on `Sigma (fun n : ℕ => Fin n → X × Y)`. -/
abbrev RandomSizeSampling (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :=
  Measure (Sigma fun n : ℕ => Fin n → X × Y)

/-- The canonical prefix filtration on `ℕ → X × Y` after observing the first `k` examples
(at indices strictly below `k`). -/
def prefixFiltration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → X × Y)) where
  seq k := Filtration.piFinset (X := fun _ : ℕ => X × Y) (Finset.range k)
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono h)
  le' k := Filtration.piFinset.le (Finset.range k)

namespace Stream

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Conditional stream law starting from a history up to step `a`, via Mathlib's Ionescu–Tulcea
`Kernel.traj`. -/
def traj (κ : (t : ℕ) → Kernel (Iic t → X × Y) (X × Y)) [∀ t, IsMarkovKernel (κ t)] (a : ℕ) :
    Kernel (Iic a → X × Y) (ℕ → X × Y) :=
  ProbabilityTheory.Kernel.traj (X := fun _ : ℕ => X × Y) κ a

/-- Unconditional stream law generated by initial law `μ₀` and history-dependent kernels `κ`. -/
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

/-- The law of the first `k` examples of a stream (`Fin k → X × Y`). -/
def firstK (k : ℕ) (S : StreamSampling X Y) : BatchSampling X Y k :=
  S.map (fun ω (i : Fin k) => ω i.1)

instance isProbabilityMeasure_firstK (k : ℕ) (S : StreamSampling X Y)
    [IsProbabilityMeasure S] : IsProbabilityMeasure (firstK k S) := by
  unfold firstK
  have hmeas : Measurable (fun (ω : ℕ → X × Y) (i : Fin k) => ω i.1) :=
    Measurable.of_eval fun i => measurable_pi_apply i.1
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Exact reduction: the first `k` examples of `Stream.iid ρ` equal `sampleLaw ρ k`. -/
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

/-- A stream whose initial law and every step kernel are constantly `ρ` is `Stream.iid ρ`. -/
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

namespace RandomSize

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Embed a fixed-`n` dataset law `S` into `RandomSizeSampling X Y`. -/
def ofFixed (n : ℕ) (S : BatchSampling X Y n) : RandomSizeSampling X Y :=
  S.map (fun d : Fin n → X × Y => (⟨n, d⟩ : Sigma fun k : ℕ => Fin k → X × Y))

/-- Sample-size marginal of a random-size sampling law (`μ.map Sigma.fst`). -/
def sizeLaw (μ : RandomSizeSampling X Y) : Measure ℕ :=
  μ.map Sigma.fst

/-- Mixture over sample sizes: draw `n ~ ν`, then draw a dataset of size `n` from `S n`. -/
def ofSizeLaw (ν : Measure ℕ) (S : (n : ℕ) → BatchSampling X Y n) :
    RandomSizeSampling X Y :=
  ν.bind fun n => ofFixed n (S n)

/-- Finite stopping time for `prefixFiltration`. -/
def IsStoppingTime (τ : (ℕ → X × Y) → ℕ) : Prop :=
  MeasureTheory.IsStoppingTime (prefixFiltration (X := X) (Y := Y))
    (fun ω => (τ ω : WithTop ℕ))

/-- A deterministic sample size is a stopping time. -/
theorem isStoppingTime_const (n : ℕ) : IsStoppingTime (X := X) (Y := Y) (fun _ => n) :=
  MeasureTheory.isStoppingTime_const (prefixFiltration (X := X) (Y := Y)) n

/-- Random-size dataset retaining the first `τ ω` examples of a stream. -/
def ofRandomIndex (τ : (ℕ → X × Y) → ℕ) (S : StreamSampling X Y) :
    RandomSizeSampling X Y :=
  S.map fun ω => ⟨τ ω, fun i : Fin (τ ω) => ω i.1⟩

/-- Random-size dataset retaining the prefix selected by an adapted stopping time. -/
def ofStoppingTime (τ : (ℕ → X × Y) → ℕ) (_hτ : IsStoppingTime τ)
    (S : StreamSampling X Y) : RandomSizeSampling X Y :=
  ofRandomIndex τ S

private lemma measurable_sigma_fst :
    Measurable (Sigma.fst : (Sigma fun n : ℕ => Fin n → X × Y) → ℕ) := by
  intro s _
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet
    ((fun d : Fin n → X × Y => (⟨n, d⟩ : Sigma fun k : ℕ => Fin k → X × Y)) ⁻¹' (Sigma.fst ⁻¹' s))
  by_cases hn : n ∈ s
  · have : (fun d : Fin n → X × Y => (⟨n, d⟩ : Sigma fun k : ℕ => Fin k → X × Y)) ⁻¹'
        (Sigma.fst ⁻¹' s) = Set.univ := by ext; simp [hn]
    rw [this]; exact MeasurableSet.univ
  · have : (fun d : Fin n → X × Y => (⟨n, d⟩ : Sigma fun k : ℕ => Fin k → X × Y)) ⁻¹'
        (Sigma.fst ⁻¹' s) = ∅ := by ext; simp [hn]
    rw [this]; exact MeasurableSet.empty

private lemma measurable_sigma_mk (n : ℕ) :
    Measurable (fun d : Fin n → X × Y => (⟨n, d⟩ : Sigma fun k : ℕ => Fin k → X × Y)) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs n

/-- Exact reduction: embedding a fixed-`n` probability law yields `sizeLaw = Measure.dirac n`. -/
theorem sizeLaw_ofFixed (n : ℕ) (S : BatchSampling X Y n) [IsProbabilityMeasure S] :
    sizeLaw (ofFixed n S) = Measure.dirac n := by
  unfold sizeLaw ofFixed
  rw [Measure.map_map measurable_sigma_fst (measurable_sigma_mk n)]
  have hcomp : Sigma.fst ∘ (fun d : Fin n → X × Y => (⟨n, d⟩ : Sigma fun k : ℕ => Fin k → X × Y)) =
      fun _ => n := rfl
  rw [hcomp, Measure.map_const, measure_univ, one_smul]

/-- Size marginal of a dataset selected by a measurable random index equals the index's law. -/
theorem sizeLaw_ofRandomIndex {τ : (ℕ → X × Y) → ℕ} (hτ : Measurable τ)
    (S : StreamSampling X Y) :
    sizeLaw (ofRandomIndex τ S) = S.map τ := by
  unfold sizeLaw ofRandomIndex
  have hstop : Measurable (fun ω : ℕ → X × Y =>
      (⟨τ ω, fun i : Fin (τ ω) => ω i.1⟩ : Sigma fun n : ℕ => Fin n → X × Y)) := by
    intro A hA
    have hpre : (fun ω : ℕ → X × Y =>
        (⟨τ ω, fun i : Fin (τ ω) => ω i.1⟩ : Sigma fun n : ℕ => Fin n → X × Y)) ⁻¹' A =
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

/-- Size marginal of a stopped dataset is the pushforward law of the stopping time. -/
theorem sizeLaw_ofStoppingTime {τ : (ℕ → X × Y) → ℕ} (hτ : IsStoppingTime τ)
    (S : StreamSampling X Y) : sizeLaw (ofStoppingTime τ hτ S) = S.map τ := by
  apply sizeLaw_ofRandomIndex _ S
  have hstop : MeasureTheory.IsStoppingTime (prefixFiltration (X := X) (Y := Y))
      (fun ω => (τ ω : WithTop ℕ)) := hτ
  intro A _
  rw [show τ ⁻¹' A = ⋃ n ∈ A, {ω | τ ω = n} by ext ω; simp]
  refine MeasurableSet.biUnion (Set.to_countable A) fun n _ =>
    (prefixFiltration (X := X) (Y := Y)).le n _ ?_
  have hevent : {ω | (τ ω : WithTop ℕ) = (n : WithTop ℕ)} = {ω | τ ω = n} := by
    ext ω
    exact WithTop.coe_inj
  rw [← hevent]
  exact hstop.measurableSet_eq_of_countable n

end RandomSize

/-- Stopped stream protocol with an almost-surely finite `WithTop ℕ`-valued stopping time. -/
structure StoppedStream (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  stream : StreamSampling X Y
  stoppingTime : (ℕ → X × Y) → WithTop ℕ
  isStoppingTime : MeasureTheory.IsStoppingTime (prefixFiltration (X := X) (Y := Y)) stoppingTime
  ae_finite : ∀ᵐ ω ∂stream, stoppingTime ω ≠ ⊤

namespace StoppedStream

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `ℕ`-valued truncation of the almost-surely finite stopping time (defaults to `0` on the null
event `stoppingTime ω = ⊤`). -/
def finiteTime (s : StoppedStream X Y) (ω : ℕ → X × Y) : ℕ :=
  (s.stoppingTime ω).untopD 0

/-- Induced random-size dataset law on `Sigma fun n : ℕ => Fin n → X × Y`. -/
def sampling (s : StoppedStream X Y) : RandomSizeSampling X Y :=
  RandomSize.ofRandomIndex s.finiteTime s.stream

/-- Almost surely, `s.stoppingTime ω` equals `(s.finiteTime ω : WithTop ℕ)`. -/
theorem stoppingTime_eq_coe_ae (s : StoppedStream X Y) :
    ∀ᵐ ω ∂s.stream, s.stoppingTime ω = (s.finiteTime ω : WithTop ℕ) := by
  filter_upwards [s.ae_finite] with ω hω
  unfold finiteTime
  cases h : s.stoppingTime ω with
  | top => exact absurd h hω
  | coe n => rfl

end StoppedStream

/-! ## Factored Learner–Environment Interactive Protocol -/

/-- Factored learner–environment interactive protocol: `env t` depends ONLY on `Action`,
never on internal learner memory `Mem`. Covers active learning, contextual bandits, and RL. -/
structure InteractiveProtocol (Mem Action Obs : Type*)
    [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs] where
  initMem : Measure Mem
  policy : (t : ℕ) → Kernel Mem Action
  env : (t : ℕ) → Kernel Action Obs
  memUpdate : (t : ℕ) → Kernel (Mem × Action × Obs) Mem

namespace InteractiveProtocol

variable {Mem Action Obs : Type*}
  [MeasurableSpace Mem] [MeasurableSpace Action] [MeasurableSpace Obs]

/-- One interaction round kernel: given current memory `m`, sample `a ~ policy t m`,
`o ~ env t a`, and next memory `m' ~ memUpdate t (m, a, o)`. -/
def roundKernel (P : InteractiveProtocol Mem Action Obs) (t : ℕ) :
    Kernel Mem (Action × Obs × Mem) :=
  let polEnv : Kernel Mem (Action × Obs) :=
    P.policy t ⊗ₖ ((P.env t).comap Prod.snd measurable_snd)
  let actObsMem : Kernel Mem ((Action × Obs) × Mem) :=
    polEnv ⊗ₖ ((P.memUpdate t).comap
      (fun p : Mem × (Action × Obs) => (p.1, p.2.1, p.2.2))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))))
  actObsMem.map (fun p => (p.1.1, p.1.2, p.2))

instance isMarkovKernel_roundKernel (P : InteractiveProtocol Mem Action Obs) (t : ℕ)
    [IsMarkovKernel (P.policy t)] [IsMarkovKernel (P.env t)]
    [IsMarkovKernel (P.memUpdate t)] :
    IsMarkovKernel (P.roundKernel t) := by
  unfold roundKernel
  dsimp only
  have h1 : IsMarkovKernel (P.policy t ⊗ₖ ((P.env t).comap Prod.snd measurable_snd)) :=
    inferInstance
  have h2 : IsMarkovKernel
      ((P.policy t ⊗ₖ ((P.env t).comap Prod.snd measurable_snd)) ⊗ₖ
        ((P.memUpdate t).comap
          (fun p : Mem × (Action × Obs) => (p.1, p.2.1, p.2.2))
          (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_snd))))) :=
    inferInstance
  exact Kernel.IsMarkovKernel.map _
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- `T`-round joint trajectory law paired with the terminal memory state. -/
def trajWithState (P : InteractiveProtocol Mem Action Obs) :
    (T : ℕ) → Measure ((Mem × (Fin T → Action × Obs × Mem)) × Mem)
  | 0 => P.initMem.map (fun m₀ => ((m₀, Fin.elim0), m₀))
  | T + 1 =>
      ((P.trajWithState T) ⊗ₘ ((P.roundKernel T).comap Prod.snd measurable_snd)).map
        (fun p => ((p.1.1.1, snocPair T (p.1.1.2, p.2)), p.2.2.2))

/-- `T`-round interaction trajectory law on `Mem × (Fin T → Action × Obs × Mem)`. -/
def trajLaw (P : InteractiveProtocol Mem Action Obs) (T : ℕ) :
    Measure (Mem × (Fin T → Action × Obs × Mem)) :=
  (P.trajWithState T).map Prod.fst

instance isProbabilityMeasure_trajWithState (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)]
    [∀ t, IsMarkovKernel (P.memUpdate t)] :
    ∀ T : ℕ, IsProbabilityMeasure (P.trajWithState T)
  | 0 => by
      unfold trajWithState
      have hmeas : Measurable (fun m₀ : Mem => ((m₀, (Fin.elim0 : Fin 0 → Action × Obs × Mem)), m₀)) :=
        (measurable_id.prodMk measurable_const).prodMk measurable_id
      exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  | T + 1 => by
      have := P.isProbabilityMeasure_trajWithState T
      unfold trajWithState
      have hmeas : Measurable
          (fun p : ((Mem × (Fin T → Action × Obs × Mem)) × Mem) × (Action × Obs × Mem) =>
            ((p.1.1.1, snocPair T (p.1.1.2, p.2)), p.2.2.2)) :=
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snocPair (Z := Action × Obs × Mem) T).comp
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Every factored interactive protocol with probability `initMem` and Markov kernels induces a
probability `T`-round trajectory law. -/
instance trajLaw_isProbabilityMeasure (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)]
    [∀ t, IsMarkovKernel (P.memUpdate t)] (T : ℕ) :
    IsProbabilityMeasure (P.trajLaw T) := by
  unfold trajLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-! ### Infinite-Horizon Interactive Stream and Non-Adaptive Reduction -/

/-- Round-`0` joint law of `(m₀, a₀, o₀)` on `(Mem × Action) × Obs`. -/
def initStep (P : InteractiveProtocol Mem Action Obs) : Measure ((Mem × Action) × Obs) :=
  (P.initMem ⊗ₘ P.policy 0) ⊗ₘ ((P.env 0).comap Prod.snd measurable_snd)

instance isProbabilityMeasure_initStep (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem] [IsMarkovKernel (P.policy 0)] [IsMarkovKernel (P.env 0)] :
    IsProbabilityMeasure P.initStep := by
  unfold initStep
  infer_instance

/-- Round-`t + 1` transition kernel generating `((m_{t+1}, a_{t+1}), o_{t+1})` from history up
to round `t`. -/
def memActKernel (P : InteractiveProtocol Mem Action Obs) (t : ℕ) :
    Kernel (Iic t → (Mem × Action) × Obs) (Mem × Action) :=
  let lastTriple : (Iic t → (Mem × Action) × Obs) → Mem × Action × Obs :=
    fun h =>
      let cur := h ⟨t, mem_Iic.mpr le_rfl⟩
      (cur.1.1, cur.1.2, cur.2)
  have hlast : Measurable lastTriple :=
    ((measurable_fst.comp (measurable_fst.comp (measurable_pi_apply _))).prodMk
      ((measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _))).prodMk
        (measurable_snd.comp (measurable_pi_apply _))))
  ((P.memUpdate t).comap lastTriple hlast) ⊗ₖ ((P.policy (t + 1)).comap Prod.snd measurable_snd)

instance isMarkovKernel_memActKernel (P : InteractiveProtocol Mem Action Obs) (t : ℕ)
    [IsMarkovKernel (P.memUpdate t)] [IsMarkovKernel (P.policy (t + 1))] :
    IsMarkovKernel (P.memActKernel t) := by
  unfold memActKernel
  dsimp only
  infer_instance

/-- Combined round-`t + 1` kernel on `(Mem × Action) × Obs` for Ionescu–Tulcea construction. -/
def streamStepKernel (P : InteractiveProtocol Mem Action Obs) (t : ℕ) :
    Kernel (Iic t → (Mem × Action) × Obs) ((Mem × Action) × Obs) :=
  P.memActKernel t ⊗ₖ
    ((P.env (t + 1)).comap (fun p : (Iic t → (Mem × Action) × Obs) × (Mem × Action) => p.2.2)
      (measurable_snd.comp measurable_snd))

instance isMarkovKernel_streamStepKernel (P : InteractiveProtocol Mem Action Obs) (t : ℕ)
    [IsMarkovKernel (P.memUpdate t)] [IsMarkovKernel (P.policy (t + 1))]
    [IsMarkovKernel (P.env (t + 1))] :
    IsMarkovKernel (P.streamStepKernel t) := by
  unfold streamStepKernel
  infer_instance

/-- Infinite-horizon joint interaction stream on `ℕ → (Mem × Action) × Obs` via Ionescu–Tulcea. -/
def jointStream (P : InteractiveProtocol Mem Action Obs)
    [∀ t, IsMarkovKernel (P.memUpdate t)]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)] :
    Measure (ℕ → (Mem × Action) × Obs) :=
  ProbabilityTheory.Kernel.trajMeasure
    (X := fun _ : ℕ => (Mem × Action) × Obs) P.initStep P.streamStepKernel

instance isProbabilityMeasure_jointStream (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.memUpdate t)]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)] :
    IsProbabilityMeasure P.jointStream := by
  unfold jointStream
  infer_instance

/-- Marginal observation stream on `ℕ → Obs` induced by an interactive protocol. -/
def obsStream (P : InteractiveProtocol Mem Action Obs)
    [∀ t, IsMarkovKernel (P.memUpdate t)]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)] :
    Measure (ℕ → Obs) :=
  P.jointStream.map fun ω t => (ω t).2

instance isProbabilityMeasure_obsStream (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.memUpdate t)]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)] :
    IsProbabilityMeasure P.obsStream := by
  unfold obsStream
  have hmeas : Measurable (fun (ω : ℕ → (Mem × Action) × Obs) (t : ℕ) => (ω t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Non-adaptive environment predicate: at every round `t`, `env t` ignores the learner's action
and outputs `μ t`. -/
def NonAdaptiveEnv (P : InteractiveProtocol Mem Action Obs) (μ : ℕ → Measure Obs) : Prop :=
  ∀ t a, P.env t a = μ t

/-- **Non-adaptive reduction for factored `InteractiveProtocol`**: when `env t` ignores `Action`
(outputting `μ t` at round `t`), the induced observation stream `P.obsStream` equals the
non-adaptive Ionescu–Tulcea stream generated by `μ 0` and constant kernels `Kernel.const _ (μ (t + 1))`. -/
theorem obsStream_eq_ofKernels_of_nonAdaptive (P : InteractiveProtocol Mem Action Obs)
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.memUpdate t)]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)]
    {μ : ℕ → Measure Obs} [∀ t, IsProbabilityMeasure (μ t)]
    (hnon : P.NonAdaptiveEnv μ) :
    P.obsStream =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ => Obs)
        (μ 0) (fun t => Kernel.const (Iic t → Obs) (μ (t + 1))) := by
  set Tnon : Measure (ℕ → Obs) :=
    ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ => Obs)
      (μ 0) (fun t => Kernel.const (Iic t → Obs) (μ (t + 1)))
  have hproj_meas : Measurable (fun (ω : ℕ → (Mem × Action) × Obs) (t : ℕ) => (ω t).2) :=
    Measurable.of_eval fun t => measurable_snd.comp (measurable_pi_apply t)
  refine eq_of_map_frestrictLe_eq fun b => ?_
  induction b with
  | zero =>
    rw [obsStream, Measure.map_map (measurable_frestrictLe 0) hproj_meas]
    have hcomm : frestrictLe 0 ∘ (fun (ω : ℕ → (Mem × Action) × Obs) (t : ℕ) => (ω t).2) =
        (fun (h : Iic 0 → (Mem × Action) × Obs) (i : Iic 0) => (h i).2) ∘ frestrictLe 0 := rfl
    have hproj0 : Measurable (fun (h : Iic 0 → (Mem × Action) × Obs) (i : Iic 0) => (h i).2) :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
    rw [hcomm, ← Measure.map_map hproj0 (measurable_frestrictLe 0),
      jointStream, trajMeasure_map_frestrictLe_zero,
      trajMeasure_map_frestrictLe_zero,
      Measure.map_map hproj0 (MeasurableEquiv.measurable _)]
    have hcomm2 : (fun (h : Iic 0 → (Mem × Action) × Obs) (i : Iic 0) => (h i).2) ∘
        (MeasurableEquiv.piUnique (fun _ : Iic 0 => (Mem × Action) × Obs)).symm =
        (MeasurableEquiv.piUnique (fun _ : Iic 0 => Obs)).symm ∘ Prod.snd := rfl
    rw [hcomm2, ← Measure.map_map (MeasurableEquiv.measurable _) measurable_snd]
    congr 1
    ext s hs
    rw [initStep, Measure.map_apply measurable_snd hs,
      Measure.compProd_apply (hs.preimage measurable_snd)]
    simp_rw [Kernel.comap_apply]
    have hsec : ∀ u : Mem × Action, P.env 0 u.2 (Prod.mk u ⁻¹' (Prod.snd ⁻¹' s)) = μ 0 s := by
      intro u
      rw [hnon 0 u.2]
      rfl
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  | succ b ih =>
    have hprojb : Measurable (fun (h : Iic b → (Mem × Action) × Obs) (i : Iic b) => (h i).2) :=
      Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
    have hjoint_next :
        P.jointStream.map (fun ω => (frestrictLe b ω, ω (b + 1))) =
          P.jointStream.map (frestrictLe b) ⊗ₘ P.streamStepKernel b :=
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => (Mem × Action) × Obs)).symm
    have hmap_pair :
        P.obsStream.map (fun ω => (frestrictLe b ω, ω (b + 1))) =
          Tnon.map (fun ω => (frestrictLe b ω, ω (b + 1))) := by
      have hpair_meas : Measurable (fun ω : ℕ → Obs => (frestrictLe b ω, ω (b + 1))) :=
        (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
      have hpair_joint_meas :
          Measurable (fun ω : ℕ → (Mem × Action) × Obs => (frestrictLe b ω, ω (b + 1))) :=
        (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
      have hf_meas : Measurable
          (fun p : (Iic b → (Mem × Action) × Obs) × ((Mem × Action) × Obs) =>
            ((fun i => (p.1 i).2), p.2.2)) :=
        (hprojb.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
      rw [obsStream, Measure.map_map hpair_meas hproj_meas]
      have hcomp_eq : (fun ω : ℕ → Obs => (frestrictLe b ω, ω (b + 1))) ∘
          (fun (ω : ℕ → (Mem × Action) × Obs) (t : ℕ) => (ω t).2) =
          (fun p : (Iic b → (Mem × Action) × Obs) × ((Mem × Action) × Obs) =>
            ((fun i => (p.1 i).2), p.2.2)) ∘
          (fun ω => (frestrictLe b ω, ω (b + 1))) := rfl
      rw [hcomp_eq, ← Measure.map_map hf_meas hpair_joint_meas, hjoint_next, streamStepKernel]
      have hζ : ∀ (a : Iic b → (Mem × Action) × Obs) (u : Mem × Action),
          (((P.env (b + 1)).comap
              (fun p : (Iic b → (Mem × Action) × Obs) × (Mem × Action) => p.2.2)
              (measurable_snd.comp measurable_snd)) :
                Kernel ((Iic b → (Mem × Action) × Obs) × (Mem × Action)) Obs) (a, u) =
            (Kernel.const (Iic b → Obs) (μ (b + 1))) (fun i => (a i).2) := by
        intro a u
        rw [Kernel.comap_apply, Kernel.const_apply]
        exact hnon (b + 1) u.2
      rw [map_compProd_forget_snd (P.jointStream.map (frestrictLe b)) (P.memActKernel b) _
        (Kernel.const (Iic b → Obs) (μ (b + 1))) (fun h i => (h i).2) hprojb hζ]
      have hmarg : (P.jointStream.map (frestrictLe b)).map (fun h i => (h i).2) =
          P.obsStream.map (frestrictLe b) := by
        rw [obsStream, Measure.map_map hprojb (measurable_frestrictLe b),
          Measure.map_map (measurable_frestrictLe b) hproj_meas]
        rfl
      rw [hmarg, ih,
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Obs)]
    have hpair_meas : Measurable (fun ω : ℕ → Obs => (frestrictLe b ω, ω (b + 1))) :=
      (measurable_frestrictLe b).prodMk (measurable_pi_apply (b + 1))
    have hL : P.obsStream.map (frestrictLe (b + 1)) =
        (P.obsStream.map (fun ω => (frestrictLe b ω, ω (b + 1)))).map (extendIic b) := by
      rw [Measure.map_map (measurable_extendIic b) hpair_meas]
      congr 1; funext ω; exact (extendIic_frestrictLe b ω).symm
    have hR : Tnon.map (frestrictLe (b + 1)) =
        (Tnon.map (fun ω => (frestrictLe b ω, ω (b + 1)))).map (extendIic b) := by
      rw [Measure.map_map (measurable_extendIic b) hpair_meas]
      congr 1; funext ω; exact (extendIic_frestrictLe b ω).symm
    rw [hL, hR, hmap_pair]

/-- Corollary: if `env t` is constantly `ρ` on `X × Y` for all rounds and actions, the
observation stream is `Stream.iid ρ`. -/
theorem obsStream_eq_iid_of_const {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : InteractiveProtocol Mem Action (X × Y))
    [IsProbabilityMeasure P.initMem]
    [∀ t, IsMarkovKernel (P.memUpdate t)]
    [∀ t, IsMarkovKernel (P.policy t)]
    [∀ t, IsMarkovKernel (P.env t)]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (hconst : ∀ t a, P.env t a = ρ) :
    P.obsStream = Stream.iid ρ := by
  rw [P.obsStream_eq_ofKernels_of_nonAdaptive (μ := fun _ => ρ) hconst]
  exact Stream.ofKernels_const ρ

end InteractiveProtocol

end OpenTheory.Objects
