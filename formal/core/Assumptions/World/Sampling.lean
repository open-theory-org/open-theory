import Objects.Protocol
import StatLean.StatisticalLearning.Core.Defs
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # World Sampling Axis: Fixed-`n`, Causal-Chain, Guarded, Fixed-Design & Stream Sampling

Layer 3 (`Assumptions.World.Sampling`) formalization of how datasets reach the learner:
* Fixed-`n` sampling primitives (`IID`, `Independent`, `MixtureOfIID`, `FixedDesign`,
  `WithoutReplacement`, `Exchangeable`, `Contaminated`, `Shifted`, `MarkovChain`, `Adaptive`,
  `Stationary`, `MDependent`, `Stratified`, `ClusterSampled`, `Bootstrap`, `CovariateShift`,
  `ImportanceWeighted`, `SelectionBiased`) + structural relations (`IID.exchangeable`,
  `IID.mDependent`, `IID.stationary`, `contaminated_zero`);
* Built-in non-degeneracy guards (`GuardedWithoutReplacement` enforcing `1 ≤ n ≤ Fintype.card X`,
  `GuardedContaminated` enforcing `ε ≤ 1`, `GuardedSelectionBiased` enforcing
  `∫⁻ sel ∉ {0, ⊤}`) with proved `IsProbabilityMeasure` theorems;
* Causal sampling chains (`Chain`, `chainLaw`) and the 4 causal-chain dimensions
  (`Chain.IgnoresPast`, `Chain.IdenticalSteps`, `Chain.Markov`, `Chain.OrderInvariant`);
* Fixed-design uncorrelated additive noise (`IsotropicNoise` & `FixedDesignAdditiveNoise` per
  `S2-GAP-4`) with proved coordinatewise mean-zero and covariance identities;
* Stream sampling predicates (`StreamIID`, `StreamStationary`, `StreamIID.prefix_iid`).

Uses `namespace OpenTheory.Assumptions.World.Sampling` for zero collision with legacy
`OpenTheory.Assumptions.Sampling`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Function OpenTheory.Objects
open scoped ENNReal RealInnerProductSpace

namespace OpenTheory.Assumptions.World.Sampling

/-! ## Fixed-`n` Batch Sampling Primitives -/

section Batch

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Label fixed inputs `x : Fin n → X` independently from task kernel `κ`. -/
def labelled (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X) : BatchSampling X Y n :=
  Measure.pi fun i => (κ (x i)).map (Prod.mk (x i))

/-- `n` IID examples from `ρ`. -/
def IID (ρ : Measure (X × Y)) (S : BatchSampling X Y n) : Prop :=
  S = StatLean.StatisticalLearning.sampleLaw ρ n

/-- Independent examples with possibly distinct marginals `ρ i`. -/
def Independent (ρ : Fin n → Measure (X × Y)) [∀ i, SigmaFinite (ρ i)]
    (S : BatchSampling X Y n) : Prop :=
  S = Measure.pi ρ

/-- Mixture of IID laws drawn from `M` (de Finetti exchangeability form). -/
def MixtureOfIID (M : Measure (Measure (X × Y))) (S : BatchSampling X Y n) : Prop :=
  S = M.bind fun ρ => StatLean.StatisticalLearning.sampleLaw ρ n

theorem iid_iff_independent {ρ : Measure (X × Y)} [SigmaFinite ρ]
    {S : BatchSampling X Y n} : IID ρ S ↔ Independent (fun _ => ρ) S :=
  Iff.rfl

/-- Fixed design: inputs are deterministic `x`, labels are independent draws from `κ`. -/
def FixedDesign (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X)
    (S : BatchSampling X Y n) : Prop :=
  S = labelled κ x

/-- `n` distinct inputs uniformly at random from finite `X`, then labelled by `κ`. -/
def WithoutReplacement [Finite X] (κ : Kernel X Y) [IsFiniteKernel κ]
    (S : BatchSampling X Y n) : Prop :=
  S = (uniformOn {x : Fin n → X | Function.Injective x}).bind (labelled κ)

/-- Order-invariant (exchangeable) dataset law. -/
def Exchangeable (S : BatchSampling X Y n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), S.map (fun d => d ∘ σ) = S

/-- Huber contamination: IID draws from `(1 - ε) • ρ + ε • Q`. -/
def Contaminated (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞) (S : BatchSampling X Y n) : Prop :=
  IID ((1 - ε) • ρ + ε • Q) S

/-- Distribution shift: IID draws from `Q`. -/
def Shifted (Q : Measure (X × Y)) (S : BatchSampling X Y n) : Prop :=
  IID Q S

theorem contaminated_zero {ρ Q : Measure (X × Y)} {S : BatchSampling X Y n} :
    Contaminated ρ Q 0 S ↔ IID ρ S := by
  simp [Contaminated]

theorem IID.exchangeable {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : BatchSampling X Y n} (h : IID ρ S) : Exchangeable S := by
  intro σ
  subst h
  have hp := measurePreserving_arrowCongr' (fun _ : Fin n => ρ) (fun _ => ρ) σ.symm
    (MeasurableEquiv.refl (X × Y)) (fun _ => MeasurePreserving.id ρ)
  have hσ : (fun d : Fin n → X × Y => d ∘ σ) =
      MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl (X × Y)) := by
    funext d
    rfl
  rw [hσ]
  exact hp.map_eq

/-! ## Dependent, Designed, and Biased Sampling -/

/-- First `n` values of an Ionescu–Tulcea process. -/
def firstValues {Z : Type*} [MeasurableSpace Z] (μ₀ : Measure Z)
    (κ : (k : ℕ) → Kernel (Π _ : Finset.Iic k, Z) Z)
    [∀ k, IsMarkovKernel (κ k)] (n : ℕ) : Measure (Fin n → Z) :=
  (Kernel.trajMeasure (X := fun _ => Z) μ₀ κ).map fun ω i => ω i.val

/-- First `n` states of a Markov chain on `X × Y`. -/
def MarkovChain (μ₀ : Measure (X × Y)) (K : Kernel (X × Y) (X × Y)) [IsMarkovKernel K]
    (S : BatchSampling X Y n) : Prop :=
  S = firstValues μ₀
    (fun k => K.comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) n

/-- Adaptive (active) batch sampling: inputs chosen by policy `π k`, labelled by `κ`. -/
def Adaptive (μ₀ : Measure X) (π : (k : ℕ) → Kernel (Π _ : Finset.Iic k, X × Y) X)
    [∀ k, IsMarkovKernel (π k)] (κ : Kernel X Y) [IsMarkovKernel κ]
    (S : BatchSampling X Y n) : Prop :=
  S = firstValues (μ₀ ⊗ₘ κ) (fun k => π k ⊗ₖ Kernel.prodMkLeft _ κ) n

/-- First `n` values of a stationary (shift-invariant) probability stream. -/
def Stationary (S : BatchSampling X Y n) : Prop :=
  ∃ P : StreamSampling X Y, IsProbabilityMeasure P ∧
    MeasurePreserving (fun ω k => ω (k + 1)) P P ∧ S = P.map fun ω i => ω i.val

/-- `m`-dependent dataset: indices `≤ k` are independent of indices `> k + m`. -/
def MDependent (m : ℕ) (S : BatchSampling X Y n) : Prop :=
  ∀ k : ℕ, IndepFun (fun d (i : {i : Fin n // i.val ≤ k}) => d i)
    (fun d (i : {i : Fin n // k + m < i.val}) => d i) S

/-- Stratified independent sampling conditioned on strata `A (stratum i)`. -/
def Stratified {r : ℕ} (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (A : Fin r → Set (X × Y))
    (stratum : Fin n → Fin r) (S : BatchSampling X Y n) : Prop :=
  Independent (fun i => ρ[|A (stratum i)]) S

/-- Cluster sampling: `k` independent clusters of `m` examples from `C`. -/
def ClusterSampled {k m : ℕ} (C : BatchSampling X Y m) [SigmaFinite C]
    (S : BatchSampling X Y (k * m)) : Prop :=
  S = (Measure.pi fun _ : Fin k => C).map
    fun d i => d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Empirical measure of a finite pool of `m` examples. -/
def empirical {m : ℕ} (pool : Fin m → X × Y) : Measure (X × Y) :=
  (uniformOn (Set.univ : Set (Fin m))).map pool

/-- Bootstrap: IID resampling from the empirical pool measure. -/
def Bootstrap {m : ℕ} (pool : Fin m → X × Y) (S : BatchSampling X Y n) : Prop :=
  IID (empirical pool) S

/-- Covariate shift: IID examples with input law `Q` and task kernel `κ`. -/
def CovariateShift (Q : Measure X) (κ : Kernel X Y) (S : BatchSampling X Y n) : Prop :=
  IID (Q ⊗ₘ κ) S

/-- Importance-weighted sampling from proposal `Q` with `ρ ≪ Q`. -/
def ImportanceWeighted (ρ Q : Measure (X × Y)) (S : BatchSampling X Y n) : Prop :=
  ρ ≪ Q ∧ Shifted Q S

/-- Selection-biased sampling: IID from `ρ` reweighted by selection weight `sel`. -/
def SelectionBiased (ρ : Measure (X × Y)) (sel : X × Y → ℝ≥0∞)
    (S : BatchSampling X Y n) : Prop :=
  IID ((∫⁻ z, sel z ∂ρ)⁻¹ • ρ.withDensity sel) S

theorem IID.mDependent {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : BatchSampling X Y n} (h : IID ρ S) (m : ℕ) : MDependent m S := by
  intro k
  subst h
  have hind : iIndepFun (fun (i : Fin n) (d : Fin n → X × Y) => d i)
      (StatLean.StatisticalLearning.sampleLaw ρ n) :=
    iIndepFun_pi (μ := fun _ : Fin n => ρ) (X := fun _ => id) (fun _ => aemeasurable_id)
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i => i.val ≤ k
  let B : Finset (Fin n) := Finset.univ.filter fun i => k + m < i.val
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hAB' := hind.indepFun_finset A B hAB (fun i => measurable_pi_apply i)
  let φ : (A → X × Y) → ({i : Fin n // i.val ≤ k} → X × Y) :=
    fun g i => g ⟨i.1, by simp [A, i.2]⟩
  let ψ : (B → X × Y) → ({i : Fin n // k + m < i.val} → X × Y) :=
    fun g i => g ⟨i.1, by simp [B, i.2]⟩
  have hφ : Measurable φ := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  exact hAB'.comp hφ hψ

theorem IID.stationary {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : BatchSampling X Y n} (h : IID ρ S) : Stationary S := by
  subst h
  have hshift : Measurable (fun (ω : ℕ → X × Y) k => ω (k + 1)) := by fun_prop
  have hfirst : Measurable (fun (ω : ℕ → X × Y) (i : Fin n) => ω i.val) := by fun_prop
  refine ⟨Measure.infinitePi fun _ : ℕ => ρ, inferInstance, ⟨hshift, ?_⟩, ?_⟩
  · refine Measure.eq_infinitePi _ fun s t ht => ?_
    classical
    have hpre : (fun (ω : ℕ → X × Y) k => ω (k + 1)) ⁻¹' Set.pi s t =
        Set.pi (s.image (· + 1) : Set ℕ) (fun j => t (j - 1)) := by
      ext ω; simp
    rw [Measure.map_apply hshift (.pi s.countable_toSet fun i _ => ht i), hpre,
      Measure.infinitePi_pi _ (fun j _ => ht (j - 1)),
      Finset.prod_image fun a _ b _ h => by simpa using h]
    simp
  · show Measure.pi (fun _ : Fin n => ρ) = _
    refine Measure.pi_eq fun t ht => ?_
    classical
    have hpre : (fun (ω : ℕ → X × Y) (i : Fin n) => ω i.val) ⁻¹' Set.univ.pi t =
        Set.pi (Finset.range n : Set ℕ) (fun j => if hj : j < n then t ⟨j, hj⟩ else Set.univ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
        Set.mem_Iio, Fin.forall_iff]
      exact forall_congr' fun i => forall_congr' fun hi => by simp [hi]
    rw [Measure.map_apply hfirst (.univ_pi ht), hpre, Measure.infinitePi_pi _ (fun j _ => by
      split_ifs <;> [exact ht _; exact .univ]), ← Fin.prod_univ_eq_prod_range]
    simp

theorem Stratified.independent {r : ℕ} {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {A : Fin r → Set (X × Y)} {stratum : Fin n → Fin r} {S : BatchSampling X Y n}
    (h : Stratified ρ A stratum S) : Independent (fun i => ρ[|A (stratum i)]) S := h

theorem Bootstrap.shifted {m : ℕ} {pool : Fin m → X × Y} {S : BatchSampling X Y n}
    (h : Bootstrap pool S) : Shifted (empirical pool) S := h

theorem CovariateShift.shifted {Q : Measure X} {κ : Kernel X Y} {S : BatchSampling X Y n}
    (h : CovariateShift Q κ S) : Shifted (Q ⊗ₘ κ) S := h

theorem ImportanceWeighted.shifted {ρ Q : Measure (X × Y)} {S : BatchSampling X Y n}
    (h : ImportanceWeighted ρ Q S) : Shifted Q S := h.2

theorem SelectionBiased.shifted {ρ : Measure (X × Y)} {sel : X × Y → ℝ≥0∞}
    {S : BatchSampling X Y n} (h : SelectionBiased ρ sel S) :
    Shifted ((∫⁻ z, sel z ∂ρ)⁻¹ • ρ.withDensity sel) S := h

end Batch

/-! ## Guarded Non-Degenerate Sampling Primitives -/

section Guarded

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

omit [MeasurableSpace X] in
/-- Non-degeneracy witness for `WithoutReplacement`: when `n ≤ Fintype.card X`, injective
`n`-tuples exist. -/
theorem injective_fin_nonempty_of_le_card [Fintype X] (h : n ≤ Fintype.card X) :
    ({x : Fin n → X | Function.Injective x}).Nonempty := by
  let e := Fintype.equivFin X
  refine ⟨fun i => e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, ?_⟩
  intro i j hij
  have h1 := e.symm.injective hij
  exact Fin.ext (Fin.mk.inj h1)

/-- Guarded without-replacement sampling: enforces `1 ≤ n ≤ Fintype.card X`,
`[MeasurableSingletonClass X]`, and Markov kernel `κ`, guaranteeing `IsProbabilityMeasure S`. -/
structure GuardedWithoutReplacement [Fintype X] [MeasurableSingletonClass X]
    (κ : Kernel X Y) [IsMarkovKernel κ] (S : BatchSampling X Y n) : Prop where
  withoutReplacement : WithoutReplacement κ S
  pos_n : 1 ≤ n
  le_card : n ≤ Fintype.card X

theorem GuardedWithoutReplacement.isProbabilityMeasure [Fintype X] [MeasurableSingletonClass X]
    {κ : Kernel X Y} [IsMarkovKernel κ] {S : BatchSampling X Y n}
    (h : GuardedWithoutReplacement κ S) :
    IsProbabilityMeasure S := by
  rw [h.withoutReplacement]
  have hne : ({x : Fin n → X | Function.Injective x}).Nonempty :=
    injective_fin_nonempty_of_le_card h.le_card
  have hfin : ({x : Fin n → X | Function.Injective x}).Finite := Set.toFinite _
  have hprob_u : IsProbabilityMeasure (uniformOn {x : Fin n → X | Function.Injective x}) :=
    isProbabilityMeasure_uniformOn hfin hne
  have hprob_lbl : ∀ x : Fin n → X, IsProbabilityMeasure (labelled κ x) := by
    intro x
    unfold labelled
    have : ∀ i : Fin n, IsProbabilityMeasure ((κ (x i)).map (Prod.mk (x i))) :=
      fun i =>
        (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance
    infer_instance
  have hmeas_lbl : Measurable (labelled (n := n) κ) := by
    intro t _
    exact (Set.toFinite _).measurableSet
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hmeas_lbl.aemeasurable]
  simp_rw [measure_univ]
  rw [lintegral_const, measure_univ, mul_one]

/-- Guarded Huber contamination: enforces `ε ≤ 1` and probability components. -/
structure GuardedContaminated (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞)
    (S : BatchSampling X Y n) : Prop where
  contaminated : Contaminated ρ Q ε S
  prob_clean : IsProbabilityMeasure ρ
  prob_noise : IsProbabilityMeasure Q
  eps_le_one : ε ≤ 1

theorem GuardedContaminated.isProbabilityMeasure_mixture
    {ρ Q : Measure (X × Y)} {ε : ℝ≥0∞} {S : BatchSampling X Y n}
    (h : GuardedContaminated ρ Q ε S) :
    IsProbabilityMeasure ((1 - ε) • ρ + ε • Q) := by
  have := h.prob_clean
  have := h.prob_noise
  constructor
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, tsub_add_cancel_of_le h.eps_le_one]

theorem GuardedContaminated.isProbabilityMeasure
    {ρ Q : Measure (X × Y)} {ε : ℝ≥0∞} {S : BatchSampling X Y n}
    (h : GuardedContaminated ρ Q ε S) :
    IsProbabilityMeasure S := by
  have := h.isProbabilityMeasure_mixture
  rw [h.contaminated]
  unfold StatLean.StatisticalLearning.sampleLaw
  infer_instance

/-- Guarded selection-biased sampling: enforces `∫⁻ sel ∂ρ ∉ {0, ⊤}`. -/
structure GuardedSelectionBiased (ρ : Measure (X × Y)) (sel : X × Y → ℝ≥0∞)
    (S : BatchSampling X Y n) : Prop where
  selectionBiased : SelectionBiased ρ sel S
  integral_ne_zero : ∫⁻ z, sel z ∂ρ ≠ 0
  integral_ne_top : ∫⁻ z, sel z ∂ρ ≠ ⊤

theorem GuardedSelectionBiased.isProbabilityMeasure_reweighted
    {ρ : Measure (X × Y)} {sel : X × Y → ℝ≥0∞} {S : BatchSampling X Y n}
    (h : GuardedSelectionBiased ρ sel S) :
    IsProbabilityMeasure ((∫⁻ z, sel z ∂ρ)⁻¹ • ρ.withDensity sel) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.inv_mul_cancel h.integral_ne_zero h.integral_ne_top]

theorem GuardedSelectionBiased.isProbabilityMeasure
    {ρ : Measure (X × Y)} {sel : X × Y → ℝ≥0∞} {S : BatchSampling X Y n}
    (h : GuardedSelectionBiased ρ sel S) :
    IsProbabilityMeasure S := by
  have := h.isProbabilityMeasure_reweighted
  rw [h.selectionBiased]
  unfold StatLean.StatisticalLearning.sampleLaw
  infer_instance

end Guarded

/-! ## Causal Sampling Chains and 4 Chain Dimensions -/

section CausalChain

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ}

/-- A causal sampling chain of length `n`: step `i` draws example `i` given the first `i`. -/
abbrev Chain (Z : Type*) [MeasurableSpace Z] (n : ℕ) :=
  (i : Fin n) → Kernel (Fin i → Z) Z

/-- Restrict a chain of length `n + 1` to its first `n` steps. -/
def Chain.init (κ : Chain Z (n + 1)) : Chain Z n :=
  fun j => κ j.castSucc

instance isMarkovKernel_chain_init (κ : Chain Z (n + 1)) [h : ∀ i, IsMarkovKernel (κ i)]
    (j : Fin n) : IsMarkovKernel (κ.init j) :=
  h j.castSucc

/-- Dataset law generated by sequentially rolling out a `Chain Z n`. -/
def chainLaw : {n : ℕ} → Chain Z n → Measure (Fin n → Z)
  | 0, _ => Measure.dirac Fin.elim0
  | n + 1, κ => ((chainLaw κ.init) ⊗ₘ κ (Fin.last n)).map (snocPair n)

@[simp]
theorem chainLaw_zero (κ : Chain Z 0) : chainLaw κ = Measure.dirac Fin.elim0 := rfl

theorem chainLaw_succ (κ : Chain Z (n + 1)) :
    chainLaw κ = ((chainLaw κ.init) ⊗ₘ κ (Fin.last n)).map (snocPair n) := rfl

instance isProbabilityMeasure_chainLaw :
    ∀ {n : ℕ} (κ : Chain Z n) [∀ i, IsMarkovKernel (κ i)], IsProbabilityMeasure (chainLaw κ)
  | 0, _, _ => by rw [chainLaw_zero]; infer_instance
  | n + 1, κ, _ => by
    have := isProbabilityMeasure_chainLaw (n := n) κ.init
    rw [chainLaw_succ]
    infer_instance

namespace Chain

/-- Dimension 1: **Ignores past** (independent steps). -/
def IgnoresPast (κ : Chain Z n) : Prop :=
  ∃ μ : Fin n → Measure Z, ∀ i, κ i = Kernel.const (Fin i → Z) (μ i)

/-- Dimension 2: **Identical steps** (identically distributed marginals). -/
def IdenticalSteps (κ : Chain Z n) : Prop :=
  ∀ i j : Fin n, (chainLaw κ).map (eval i) = (chainLaw κ).map (eval j)

/-- Dimension 3: **Markov** (step `i` depends on past only through step `i - 1`). -/
def Markov (κ : Chain Z n) : Prop :=
  ∀ (i : Fin n) (x y : Fin i → Z), (∀ j : Fin i, (j : ℕ) + 1 = i → x j = y j) → κ i x = κ i y

/-- Dimension 4: **Order-invariant / exchangeable** generated dataset law. -/
def OrderInvariant (κ : Chain Z n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (chainLaw κ).map (fun d => d ∘ σ) = chainLaw κ

theorem IgnoresPast.markov {κ : Chain Z n} (h : κ.IgnoresPast) : κ.Markov := by
  obtain ⟨μ, hμ⟩ := h
  intro i x y _
  simp [hμ]

theorem OrderInvariant.identicalSteps {κ : Chain Z n} (h : κ.OrderInvariant) :
    κ.IdenticalSteps := by
  intro i j
  have hswap := h (Equiv.swap i j)
  have hperm : Measurable (fun d : Fin n → Z => d ∘ Equiv.swap i j) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (Equiv.swap i j k)
  calc (chainLaw κ).map (eval i)
      = ((chainLaw κ).map (fun d => d ∘ Equiv.swap i j)).map (eval i) := by rw [hswap]
    _ = (chainLaw κ).map (eval i ∘ fun d => d ∘ Equiv.swap i j) :=
        Measure.map_map (measurable_pi_apply i) hperm
    _ = (chainLaw κ).map (eval j) := by
        congr 1
        funext d
        simp [eval]

end Chain

end CausalChain

/-! ## Fixed-Design Uncorrelated Additive Noise (`S2-GAP-4`) -/

section FixedDesignNoise

/-- Mean-zero isotropic second-moment noise (does NOT require coordinatewise product
independence! Directly grounds `S2-GAP-4` fixed-design risk and ridge regression theorems). -/
structure IsotropicNoise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (σ : ℝ) : Prop where
  integrable_id : Integrable (fun z : E => z) μ
  mean_zero : ∫ z, z ∂μ = 0
  second : ∀ u v : E, Integrable (fun z => ⟪u, z⟫ * ⟪v, z⟫) μ
  covar : ∀ u v : E, ∫ z, ⟪u, z⟫ * ⟪v, z⟫ ∂μ = σ ^ 2 * ⟪u, v⟫

/-- Fixed-design additive noise sampling on design points `xs : Fin n → X` and target `f_star`. -/
def FixedDesignAdditiveNoise {X : Type*} {n : ℕ} [MeasurableSpace X]
    (xs : Fin n → X) (f_star : X → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    (sampling : BatchSampling X ℝ n) : Prop :=
  IsotropicNoise μ σ ∧ sampling = μ.map (fun ε i => (xs i, f_star (xs i) + ε i))

/-- Every linear projection `z ↦ ⟪u, z⟫` of an `IsotropicNoise` vector has mean zero. -/
theorem IsotropicNoise.inner_mean_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {σ : ℝ} (h : IsotropicNoise μ σ)
    (u : E) :
    ∫ z, ⟪u, z⟫ ∂μ = 0 := by
  have hcomm := (innerSL ℝ u).integral_comp_comm h.integrable_id
  simpa [innerSL_apply_apply, h.mean_zero] using hcomm

/-- Helper: inner product with standard basis vector `EuclideanSpace.single i 1` extracts
coordinate `i`. -/
private lemma inner_single_one_eq_apply {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), z⟫ = z i := by
  simp [EuclideanSpace.inner_single_left]

/-- Every coordinate `z i` of an `IsotropicNoise` vector on `EuclideanSpace ℝ (Fin n)` has mean
zero. -/
theorem IsotropicNoise.coord_mean_zero {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
    (h : IsotropicNoise μ σ) (i : Fin n) :
    ∫ z, z i ∂μ = 0 := by
  have h0 := h.inner_mean_zero (EuclideanSpace.single i (1 : ℝ))
  simpa only [inner_single_one_eq_apply] using h0

/-- Coordinatewise covariance of `IsotropicNoise` on `EuclideanSpace ℝ (Fin n)`:
`∫ z, z i * z j ∂μ = if i = j then σ ^ 2 else 0`. -/
theorem IsotropicNoise.coord_covar {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
    (h : IsotropicNoise μ σ) (i j : Fin n) :
    ∫ z, z i * z j ∂μ = if i = j then σ ^ 2 else 0 := by
  have hc := h.covar (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simp only [inner_single_one_eq_apply, PiLp.single_apply] at hc
  by_cases hij : i = j
  · subst hij
    simpa using hc
  · have hji : j ≠ i := Ne.symm hij
    simpa [hij, hji] using hc

end FixedDesignNoise

/-! ## Stream Sampling Predicates -/

section StreamPredicates

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- IID infinite stream drawn from `ρ`. -/
def StreamIID (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (S : StreamSampling X Y) : Prop :=
  S = Stream.iid ρ

/-- Stationary (shift-invariant) infinite probability stream. -/
def StreamStationary (S : StreamSampling X Y) : Prop :=
  IsProbabilityMeasure S ∧ MeasurePreserving (fun ω k => ω (k + 1)) S S

/-- Any finite prefix of a `StreamIID ρ` stream satisfies fixed-size `IID ρ`. -/
theorem StreamIID.prefix_iid {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : StreamSampling X Y} (h : StreamIID ρ S) (k : ℕ) :
    IID ρ (Stream.firstK k S) := by
  rw [h, IID, Stream.prefix_iid_eq]

end StreamPredicates

end OpenTheory.Assumptions.World.Sampling
