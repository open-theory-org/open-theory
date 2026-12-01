import Assumptions.Basic
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.ProductMeasure

/-! # Sampling axis: how the dataset reaches the learner

Primitives on the dataset law `S : Measure (Fin n → X × Y)`, relative to the law of one
example `ρ = population ⊗ₘ task` or to the task kernel `κ`:

| Primitive | The dataset is |
| --- | --- |
| `IID` | `n` independent draws from `ρ` (StatLean `sampleLaw`, i.e. `Measure.pi`) |
| `Independent` | independent draws, example `i` from its own law `ρ i` (stratified, heterogeneous) |
| `MixtureOfIID` | IID given a random law drawn from `M` (de Finetti form of exchangeability) |
| `FixedDesign` | fixed inputs `x`, independent labels from `κ` |
| `WithoutReplacement` | `n` distinct inputs drawn uniformly from a finite space, then labelled |
| `Exchangeable` | any law invariant under reordering the examples |
| `Contaminated` | IID from the Huber mixture `(1 - ε) ρ + ε Q` |
| `Shifted` | IID from a law `Q` other than the one the risk is measured on |

`WithoutReplacement` is the standard protocol for finite tasks such as modular addition, where a
fraction of all input pairs is the training set; it is not IID. Design-based sampling of a
committed pool from a public seed is `Foundations.Probability.DesignSampling`. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Assumptions.Sampling

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- Label fixed inputs independently from the task kernel. -/
def labelled (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X) : Measure (Fin n → X × Y) :=
  Measure.pi fun i => (κ (x i)).map (Prod.mk (x i))

/-- `n` IID examples from `ρ`. -/
def IID (ρ : Measure (X × Y)) (S : Measure (Fin n → X × Y)) : Prop :=
  S = StatLean.StatisticalLearning.sampleLaw ρ n

/-- Independent examples with possibly different laws. -/
def Independent (ρ : Fin n → Measure (X × Y)) [∀ i, SigmaFinite (ρ i)]
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = Measure.pi ρ

/-- IID given a law drawn at random from `M`. -/
def MixtureOfIID (M : Measure (Measure (X × Y))) (S : Measure (Fin n → X × Y)) : Prop :=
  S = M.bind fun ρ => StatLean.StatisticalLearning.sampleLaw ρ n

/-- IID sampling is independent sampling with one common law. -/
theorem iid_iff_independent {ρ : Measure (X × Y)} [SigmaFinite ρ]
    {S : Measure (Fin n → X × Y)} : IID ρ S ↔ Independent (fun _ => ρ) S := Iff.rfl

/-- Fixed design: the inputs are `x`, the labels are independent draws from `κ`. -/
def FixedDesign (κ : Kernel X Y) [IsFiniteKernel κ] (x : Fin n → X)
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = labelled κ x

/-- `n` distinct inputs, uniformly at random from the finite input space, then labelled. -/
def WithoutReplacement [Finite X] (κ : Kernel X Y) [IsFiniteKernel κ]
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = (uniformOn {x : Fin n → X | Function.Injective x}).bind (labelled κ)

/-- The dataset law does not depend on the order of the examples. -/
def Exchangeable (S : Measure (Fin n → X × Y)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), S.map (fun d => d ∘ σ) = S

/-- Huber contamination: IID draws from `(1 - ε) ρ + ε Q`. -/
def Contaminated (ρ Q : Measure (X × Y)) (ε : ℝ≥0∞) (S : Measure (Fin n → X × Y)) : Prop :=
  IID ((1 - ε) • ρ + ε • Q) S

/-- Distribution shift: IID draws from `Q` (the risk is measured on the setting's own law). -/
def Shifted (Q : Measure (X × Y)) (S : Measure (Fin n → X × Y)) : Prop := IID Q S

/-- Contamination with `ε = 0` is IID sampling. -/
theorem contaminated_zero {ρ Q : Measure (X × Y)} {S : Measure (Fin n → X × Y)} :
    Contaminated ρ Q 0 S ↔ IID ρ S := by
  simp [Contaminated]

/-- IID sampling is exchangeable. -/
theorem IID.exchangeable {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Measure (Fin n → X × Y)} (h : IID ρ S) : Exchangeable S := by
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

end OpenTheory.Assumptions.Sampling

/-! ## Dependent, designed and biased sampling

More ways the dataset reaches the learner, each built from Mathlib:

| Primitive | The dataset is |
| --- | --- |
| `MarkovChain` | the first `n` states of a Markov chain on `X × Y` (Ionescu-Tulcea, `Kernel.trajMeasure`) |
| `Adaptive` | inputs chosen one at a time by a policy given the examples so far (active learning), labelled by the task |
| `Stationary` | `n` consecutive values of a shift-invariant process (`MeasurePreserving` shift) |
| `MDependent` | examples more than `m` apart are independent (`IndepFun`) |
| `Stratified` | example `i` drawn from `ρ` conditioned on its stratum (`μ[|s]`), independently |
| `ClusterSampled` | `k` independent clusters of `m` examples, each cluster from a law `C` |
| `Bootstrap` | IID from the empirical law of a fixed pool (resampling with replacement) |
| `CovariateShift` | IID with inputs from `Q` and labels from the task |
| `ImportanceWeighted` | IID from a proposal `Q` with `ρ ≪ Q`, so the weights `dρ/dQ` exist |
| `SelectionBiased` | IID from `ρ` reweighted by the probability `sel` that an example is kept |

IID sampling is stationary (`IID.stationary`: the first values of Mathlib's `Measure.infinitePi`,
which the shift preserves) and `m`-dependent for every `m` (`IID.mDependent`). Poisson sampling
(each example of a pool kept independently) gives a dataset of random size and is outside the
fixed-`n` setting. -/

namespace OpenTheory.Assumptions.Sampling

section Process

variable {Z : Type*} [MeasurableSpace Z]

/-- The first `n` values of the process started from `μ₀` whose value `k + 1` is drawn from
`κ k` given the values `0, …, k` (Ionescu-Tulcea, Mathlib `Kernel.trajMeasure`). -/
noncomputable def firstValues (μ₀ : Measure Z) (κ : (k : ℕ) → Kernel (Π _ : Finset.Iic k, Z) Z)
    [∀ k, IsMarkovKernel (κ k)] (n : ℕ) : Measure (Fin n → Z) :=
  (Kernel.trajMeasure (X := fun _ => Z) μ₀ κ).map fun ω i => ω i.val

end Process

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

/-- The examples are the first `n` states of a Markov chain on `X × Y` with initial law `μ₀`
and transition kernel `K`. -/
def MarkovChain (μ₀ : Measure (X × Y)) (K : Kernel (X × Y) (X × Y)) [IsMarkovKernel K]
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = firstValues μ₀
    (fun k => K.comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) n

/-- Adaptive (active) sampling: the first input is drawn from `μ₀`, input `k + 1` from the policy
`π k` given the examples so far, and every input is labelled by the task `κ`. -/
def Adaptive (μ₀ : Measure X) (π : (k : ℕ) → Kernel (Π _ : Finset.Iic k, X × Y) X)
    [∀ k, IsMarkovKernel (π k)] (κ : Kernel X Y) [IsMarkovKernel κ]
    (S : Measure (Fin n → X × Y)) : Prop :=
  S = firstValues (μ₀ ⊗ₘ κ) (fun k => π k ⊗ₖ Kernel.prodMkLeft _ κ) n

/-- The examples are `n` consecutive values of a stationary process: a law on sequences that the
shift preserves. -/
def Stationary (S : Measure (Fin n → X × Y)) : Prop :=
  ∃ P : Measure (ℕ → X × Y), IsProbabilityMeasure P ∧
    MeasurePreserving (fun ω k => ω (k + 1)) P P ∧ S = P.map fun ω i => ω i.val

/-- `m`-dependence: for every `k`, the examples at positions `≤ k` are independent of those at
positions `> k + m` (`m = 0`: the examples are independent). -/
def MDependent (m : ℕ) (S : Measure (Fin n → X × Y)) : Prop :=
  ∀ k : ℕ, IndepFun (fun d (i : {i : Fin n // i.val ≤ k}) => d i)
    (fun d (i : {i : Fin n // k + m < i.val}) => d i) S

/-- Stratified sampling: example `i` is drawn from `ρ` conditioned on its stratum
`A (stratum i)`, independently of the others. -/
def Stratified {r : ℕ} (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (A : Fin r → Set (X × Y))
    (stratum : Fin n → Fin r) (S : Measure (Fin n → X × Y)) : Prop :=
  Independent (fun i => ρ[|A (stratum i)]) S

/-- Cluster sampling: `k` independent clusters of `m` examples, each cluster drawn from `C`;
example `(j, l)` of the dataset is example `l` of cluster `j`. -/
def ClusterSampled {k m : ℕ} (C : Measure (Fin m → X × Y)) [SigmaFinite C]
    (S : Measure (Fin (k * m) → X × Y)) : Prop :=
  S = (Measure.pi fun _ : Fin k => C).map
    fun d i => d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The empirical law of a pool of `m` examples. -/
noncomputable def empirical {m : ℕ} (pool : Fin m → X × Y) : Measure (X × Y) :=
  (uniformOn (Set.univ : Set (Fin m))).map pool

/-- Bootstrap: IID draws from the empirical law of the pool (resampling with replacement). -/
def Bootstrap {m : ℕ} (pool : Fin m → X × Y) (S : Measure (Fin n → X × Y)) : Prop :=
  IID (empirical pool) S

/-- Covariate shift: IID examples whose inputs follow `Q` and whose labels follow the task `κ`. -/
def CovariateShift (Q : Measure X) (κ : Kernel X Y) (S : Measure (Fin n → X × Y)) : Prop :=
  IID (dataLaw Q κ) S

/-- Importance sampling: IID draws from a proposal `Q` that dominates `ρ`, so that the learner can
reweight by `dρ/dQ` (Mathlib `Measure.rnDeriv`). -/
def ImportanceWeighted (ρ Q : Measure (X × Y)) (S : Measure (Fin n → X × Y)) : Prop :=
  ρ ≪ Q ∧ Shifted Q S

/-- Selection bias: IID draws from `ρ` reweighted by the probability `sel z` that the example `z`
is kept (missing data not at random when `sel` depends on the label). -/
def SelectionBiased (ρ : Measure (X × Y)) (sel : X × Y → ℝ≥0∞)
    (S : Measure (Fin n → X × Y)) : Prop :=
  IID ((∫⁻ z, sel z ∂ρ)⁻¹ • ρ.withDensity sel) S

/-- IID examples are `m`-dependent for every `m` (Mathlib `iIndepFun_pi`). -/
theorem IID.mDependent {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Measure (Fin n → X × Y)} (h : IID ρ S) (m : ℕ) : MDependent m S := by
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

/-- IID examples are `n` consecutive values of the stationary IID process (Mathlib
`Measure.infinitePi`, shift-invariant by `eq_infinitePi`). -/
theorem IID.stationary {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Measure (Fin n → X × Y)} (h : IID ρ S) : Stationary S := by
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
      Measure.infinitePi_pi _ (fun j _ => ht (j - 1)), Finset.prod_image fun a _ b _ h => by simpa using h]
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

/-- Stratified sampling is independent sampling. -/
theorem Stratified.independent {r : ℕ} {ρ : Measure (X × Y)} [IsFiniteMeasure ρ]
    {A : Fin r → Set (X × Y)} {stratum : Fin n → Fin r} {S : Measure (Fin n → X × Y)}
    (h : Stratified ρ A stratum S) : Independent (fun i => ρ[|A (stratum i)]) S := h

/-- The bootstrap is IID sampling from another law (shifted). -/
theorem Bootstrap.shifted {m : ℕ} {pool : Fin m → X × Y} {S : Measure (Fin n → X × Y)}
    (h : Bootstrap pool S) : Shifted (empirical pool) S := h

/-- Covariate shift is IID sampling from another law (shifted). -/
theorem CovariateShift.shifted {Q : Measure X} {κ : Kernel X Y} {S : Measure (Fin n → X × Y)}
    (h : CovariateShift Q κ S) : Shifted (dataLaw Q κ) S := h

/-- Importance sampling draws from the proposal (shifted). -/
theorem ImportanceWeighted.shifted {ρ Q : Measure (X × Y)} {S : Measure (Fin n → X × Y)}
    (h : ImportanceWeighted ρ Q S) : Shifted Q S := h.2

/-- Selection bias is IID sampling from another law (shifted). -/
theorem SelectionBiased.shifted {ρ : Measure (X × Y)} {sel : X × Y → ℝ≥0∞}
    {S : Measure (Fin n → X × Y)} (h : SelectionBiased ρ sel S) :
    Shifted ((∫⁻ z, sel z ∂ρ)⁻¹ • ρ.withDensity sel) S := h

end OpenTheory.Assumptions.Sampling
