import Objects.Setup
import Objects.Objective.LossAtom
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! # Layer 3 Instance Family: `k`-Sparse Parity & XOR (`Assumptions/Instances/SparseParity.lean`)

Formalizes the `k`-sparse parity and XOR instance family over BOTH `Fin d → ZMod 2` and
`Fin d → Bool` (with an exact equivalence bridge `boolParityTarget_equiv_parityTarget`) directly
on the canonical Layer 2/3 spine (`Objects.BatchSetup`, `Assumptions.Lattice`,
`Assumptions.World.{Population,Task,Sampling}`, `Assumptions.Learner.{Architecture,Objective}`):

* **Target & task structure (`ZMod 2` and `Bool`)**: `parityTarget`, `parityTask`,
  `boolParityTarget`, `boolParityTask`, proved `Task.Deterministic`, `Task.Junta J`,
  `Task.IsAddHom`, `Task.FactorsThrough`, `Task.KernelFactorsThrough`, support-flip sensitivity &
  off-support invariance, and exact support identifiability (`parityTarget_eq_iff`,
  `parityTask_eq_iff`, `boolParityTarget_eq_iff`);
* **Regions & lattice inclusions**: fixed-support `region`, unknown-support `kSparseRegion`,
  `xorRegion`, `boolRegion`, and `boolKSparseRegion`, with proved inclusions into
  `Population.Uniform`, `Population.Probability`, `Sampling.Exchangeable`, and
  `Sampling.Stationary`;
* **Tier-A `WellPosedWitnessed` non-vacuity certificates** for every region (`region`,
  `kSparseRegion` for all `k ≤ d`, `xorRegion`, `boolRegion`, `boolKSparseRegion`), including
  joint learner-axis intersections (`LossIs (LossAtom.zeroOne _)`, `Bounded01`, `FiniteClass`,
  `Realizes`, `PointwiseSeparableClass`).

Uses `namespace OpenTheory.Assumptions.Instances.SparseParity` for zero collision with legacy
`Assumptions/Instances/Parity.lean`. -/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Objects OpenTheory.Objects.Optimizer
open OpenTheory.Objects.Objective OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open scoped Classical ENNReal

namespace OpenTheory.Assumptions.Instances.SparseParity

/-! ## 1. `ZMod 2` Sparse Parity Target, Support Identifiability & Task Kernel -/

section ZMod2Parity

variable (d : ℕ) (J : Finset (Fin d))

/-- Parity of the bits in `J ⊆ Fin d` over `ZMod 2`: `x ↦ ∑ i ∈ J, x i`. -/
def parityTarget (x : Fin d → ZMod 2) : ZMod 2 :=
  ∑ i ∈ J, x i

/-- Noiseless Markov task kernel for sparse parity on `Fin d → ZMod 2`. -/
def parityTask : Kernel (Fin d → ZMod 2) (ZMod 2) :=
  Kernel.deterministic (parityTarget d J) (measurable_of_countable _)

instance instIsMarkovKernelParityTask : IsMarkovKernel (parityTask d J) := by
  unfold parityTask
  infer_instance

theorem parityTask_deterministic : Task.Deterministic (parityTask d J) (parityTarget d J) :=
  fun x => Kernel.deterministic_apply _ x

/-- `parityTarget d J` depends only on coordinates in `J` (`|J|`-junta). -/
theorem parityTarget_junta : Task.Junta J (parityTarget d J) :=
  fun _ _ h => Finset.sum_congr rfl h

/-- `parityTarget d J` is an additive homomorphism `(ZMod 2)^d →+ ZMod 2` (`𝔽₂`-linear). -/
theorem parityTarget_isAddHom : Task.IsAddHom (parityTarget d J) :=
  ⟨{ toFun := parityTarget d J
     map_zero' := by simp [parityTarget]
     map_add' := fun x y => by simp [parityTarget, Finset.sum_add_distrib] }, rfl⟩

/-- `parityTarget d J` factors through coordinate restriction to `J`. -/
theorem parityTarget_factorsThrough :
    Task.FactorsThrough (parityTarget d J) (fun x (i : J) => x i) :=
  (parityTarget_junta d J).factorsThrough

theorem parityTask_kernelFactorsThrough :
    Task.KernelFactorsThrough (parityTask d J) (fun x (i : J) => x i) :=
  (parityTask_deterministic d J).kernelFactorsThrough (parityTarget_factorsThrough d J)

/-- Standard basis vector `e_i` in `Fin d → ZMod 2`. -/
def basisBit {d : ℕ} (i : Fin d) : Fin d → ZMod 2 :=
  fun j => if j = i then 1 else 0

theorem parityTarget_basisBit {d : ℕ} (J : Finset (Fin d)) (i : Fin d) :
    parityTarget d J (basisBit i) = if i ∈ J then 1 else 0 := by
  unfold parityTarget basisBit
  by_cases hi : i ∈ J
  · rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji; simp [hji]
    · intro hni; exact absurd hi hni
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]

/-- Flipping a coordinate outside `J` leaves `parityTarget d J` invariant. -/
theorem parityTarget_flip_off_support {d : ℕ} (J : Finset (Fin d)) (x : Fin d → ZMod 2)
    {i : Fin d} (hi : i ∉ J) :
    parityTarget d J (x + basisBit i) = parityTarget d J x := by
  have hadd : parityTarget d J (x + basisBit i) =
      parityTarget d J x + parityTarget d J (basisBit i) := by
    simp [parityTarget, Finset.sum_add_distrib]
  rw [hadd, parityTarget_basisBit, ite_eq_right hi, add_zero]

/-- Flipping any coordinate inside `J` strictly changes `parityTarget d J`. -/
theorem parityTarget_flip_in_support {d : ℕ} (J : Finset (Fin d)) (x : Fin d → ZMod 2)
    {i : Fin d} (hi : i ∈ J) :
    parityTarget d J (x + basisBit i) ≠ parityTarget d J x := by
  have hadd : parityTarget d J (x + basisBit i) =
      parityTarget d J x + parityTarget d J (basisBit i) := by
    simp [parityTarget, Finset.sum_add_distrib]
  rw [hadd, parityTarget_basisBit, ite_eq_left hi]
  intro heq
  have h1 : (1 : ZMod 2) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
  exact one_ne_zero h1

/-- **Exact Support Identifiability**: two parity targets agree iff their supports coincide. -/
theorem parityTarget_eq_iff {d : ℕ} {J₁ J₂ : Finset (Fin d)} :
    parityTarget d J₁ = parityTarget d J₂ ↔ J₁ = J₂ := by
  constructor
  · intro h
    ext i
    have hi := congrFun h (basisBit i)
    rw [parityTarget_basisBit, parityTarget_basisBit] at hi
    by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂
    · simp [h1, h2]
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · simp [h1, h2]
  · intro h; subst h; rfl

/-- Two sparse parity task kernels agree iff their support subsets coincide. -/
theorem parityTask_eq_iff {d : ℕ} {J₁ J₂ : Finset (Fin d)} :
    parityTask d J₁ = parityTask d J₂ ↔ J₁ = J₂ := by
  constructor
  · intro h
    refine (parityTarget_eq_iff (d := d)).mp ?_
    funext x
    have hx : Measure.dirac (parityTarget d J₁ x) = Measure.dirac (parityTarget d J₂ x) := by
      have h1 := congrArg (fun κ : Kernel (Fin d → ZMod 2) (ZMod 2) => κ x) h
      simpa [parityTask, Kernel.deterministic_apply] using h1
    have h2 := congrArg (fun μ : Measure (ZMod 2) => μ {parityTarget d J₁ x}) hx
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h2
    by_contra hne
    simp [Ne.symm hne] at h2
  · intro h; subst h; rfl

end ZMod2Parity

/-! ## 2. `Bool` Sparse Parity Formulation & Exact Equivalence to `ZMod 2` -/

section BoolParity

/-- Canonical bijection `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

@[simp] theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := rfl
@[simp] theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := rfl

/-- Boolean sparse parity target on `Fin d → Bool`, defined directly via `boolEquivZMod2`. -/
def boolParityTarget (d : ℕ) (J : Finset (Fin d)) (x : Fin d → Bool) : Bool :=
  boolEquivZMod2.symm (parityTarget d J (fun i => boolEquivZMod2 (x i)))

/-- Noiseless Markov task kernel for Boolean sparse parity. -/
def boolParityTask (d : ℕ) (J : Finset (Fin d)) : Kernel (Fin d → Bool) Bool :=
  Kernel.deterministic (boolParityTarget d J) (measurable_of_countable _)

instance instIsMarkovKernelBoolParityTask (d : ℕ) (J : Finset (Fin d)) :
    IsMarkovKernel (boolParityTask d J) := by
  unfold boolParityTask
  infer_instance

theorem boolParityTask_deterministic (d : ℕ) (J : Finset (Fin d)) :
    Task.Deterministic (boolParityTask d J) (boolParityTarget d J) :=
  fun x => Kernel.deterministic_apply _ x

/-- Exact equivariance bridge connecting `boolParityTarget` and `parityTarget`. -/
theorem boolParityTarget_equiv_parityTarget (d : ℕ) (J : Finset (Fin d)) (x : Fin d → Bool) :
    boolEquivZMod2 (boolParityTarget d J x) =
      parityTarget d J (fun i => boolEquivZMod2 (x i)) :=
  boolEquivZMod2.apply_symm_apply _

theorem boolParityTarget_junta (d : ℕ) (J : Finset (Fin d)) :
    Task.Junta J (boolParityTarget d J) := by
  intro x x' h
  unfold boolParityTarget
  congr 1
  exact parityTarget_junta d J _ _ fun i hi => congrArg boolEquivZMod2 (h i hi)

theorem boolParityTarget_factorsThrough (d : ℕ) (J : Finset (Fin d)) :
    Task.FactorsThrough (boolParityTarget d J) (fun x (i : J) => x i) :=
  (boolParityTarget_junta d J).factorsThrough

theorem boolParityTarget_eq_iff {d : ℕ} {J₁ J₂ : Finset (Fin d)} :
    boolParityTarget d J₁ = boolParityTarget d J₂ ↔ J₁ = J₂ := by
  constructor
  · intro h
    refine (parityTarget_eq_iff (d := d)).mp ?_
    funext z
    have hz := congrFun h (fun i => boolEquivZMod2.symm (z i))
    have hz' := congrArg boolEquivZMod2 hz
    simpa only [boolParityTarget_equiv_parityTarget, Equiv.apply_symm_apply] using hz'
  · intro h; subst h; rfl

end BoolParity

/-! ## 3. Regions & Lattice Inclusions (`Objects.BatchSetup`) -/

section Regions

/-- Fixed-support sparse parity region on `Fin d → ZMod 2` with uniform population and IID
sampling (`n` examples). -/
def region (d : ℕ) (J : Finset (Fin d)) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (Fin d → ZMod 2) (ZMod 2) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    s.world.task = parityTask d J ∧
    Sampling.IID s.world.dataLaw s.sampling}

/-- Unknown-support `k`-sparse parity family on `Fin d → ZMod 2` (`|J| = k`), uniform population,
and IID sampling. -/
def kSparseRegion (d k : ℕ) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (Fin d → ZMod 2) (ZMod 2) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    ∃ J : Finset (Fin d), J.card = k ∧ s.world.task = parityTask d J ∧
      Sampling.IID s.world.dataLaw s.sampling}

/-- Two-bit XOR instance (`d = 2`, `J = {0, 1}`). -/
def xorRegion (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (Fin 2 → ZMod 2) (ZMod 2) O Θ U n :=
  region 2 Finset.univ O Θ U n

/-- Fixed-support Boolean sparse parity region on `Fin d → Bool`. -/
def boolRegion (d : ℕ) (J : Finset (Fin d)) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (Fin d → Bool) Bool O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    s.world.task = boolParityTask d J ∧
    Sampling.IID s.world.dataLaw s.sampling}

/-- Unknown-support Boolean `k`-sparse parity region on `Fin d → Bool` (`|J| = k`). -/
def boolKSparseRegion (d k : ℕ) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (Fin d → Bool) Bool O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    ∃ J : Finset (Fin d), J.card = k ∧ s.world.task = boolParityTask d J ∧
      Sampling.IID s.world.dataLaw s.sampling}

theorem region_subset_kSparseRegion {d k : ℕ} {J : Finset (Fin d)} (hcard : J.card = k)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    region d J O Θ U n ⊆ kSparseRegion d k O Θ U n :=
  fun _ hs => ⟨hs.1, J, hcard, hs.2.1, hs.2.2⟩

theorem xorRegion_subset_kSparseRegion (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    xorRegion O Θ U n ⊆ kSparseRegion 2 2 O Θ U n :=
  region_subset_kSparseRegion (by decide : (Finset.univ : Finset (Fin 2)).card = 2) O Θ U n

theorem boolRegion_subset_boolKSparseRegion {d k : ℕ} {J : Finset (Fin d)} (hcard : J.card = k)
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    boolRegion d J O Θ U n ⊆ boolKSparseRegion d k O Θ U n :=
  fun _ hs => ⟨hs.1, J, hcard, hs.2.1, hs.2.2⟩

theorem region_subset_uniform (d : ℕ) (J : Finset (Fin d))
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    region d J O Θ U n ⊆ Region.ofPopulation Population.Uniform :=
  fun _ hs => hs.1

theorem region_subset_probability (d : ℕ) (J : Finset (Fin d))
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    region d J O Θ U n ⊆ Region.ofPopulation Population.Probability :=
  fun _ hs => hs.1.probability

theorem kSparseRegion_subset_uniform (d k : ℕ) (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    kSparseRegion d k O Θ U n ⊆ Region.ofPopulation Population.Uniform :=
  fun _ hs => hs.1

theorem region_subset_exchangeable (d : ℕ) (J : Finset (Fin d))
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    region d J O Θ U n ⊆ Region.ofSampling Sampling.Exchangeable := by
  intro s hs
  have hpop : IsProbabilityMeasure s.world.population := hs.1.probability
  have htask : IsMarkovKernel s.world.task := by
    rw [hs.2.1]; exact instIsMarkovKernelParityTask d J
  have hdata : IsProbabilityMeasure s.world.dataLaw := by
    unfold World.dataLaw; infer_instance
  exact hs.2.2.exchangeable

theorem region_subset_stationary (d : ℕ) (J : Finset (Fin d))
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    region d J O Θ U n ⊆ Region.ofSampling Sampling.Stationary := by
  intro s hs
  have hpop : IsProbabilityMeasure s.world.population := hs.1.probability
  have htask : IsMarkovKernel s.world.task := by
    rw [hs.2.1]; exact instIsMarkovKernelParityTask d J
  have hdata : IsProbabilityMeasure s.world.dataLaw := by
    unfold World.dataLaw; infer_instance
  exact hs.2.2.stationary

end Regions

/-! ## 4. Tier-A `WellPosedWitnessed` Non-Vacuity Certificates -/

section Witnesses

private def constAlgo {D Θ : Type*} [MeasurableSpace Θ] (θ₀ : Θ) :
    Algorithm ℕ D Θ Θ where
  init := Measure.dirac θ₀
  stateLaw := fun _ _ => Measure.dirac θ₀
  stateLaw_zero := fun _ => rfl
  params := id

/-- Canonical `BatchSetup` witness for `ZMod 2` sparse parity under IID sampling and
`LossAtom.zeroOne (ZMod 2)`. -/
def parityWitnessSetup (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2)
      ((Fin d → ZMod 2) → ZMod 2) ((Fin d → ZMod 2) → ZMod 2) n where
  world :=
    { population := uniformOn (Set.univ : Set (Fin d → ZMod 2))
      task := parityTask d J }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set (Fin d → ZMod 2))) ⊗ₘ parityTask d J) n
  model := fun f x => f x
  algorithm := constAlgo (parityTarget d J)
  loss := (LossAtom.zeroOne (ZMod 2)).evalEReal

/-- Canonical `BatchSetup` witness for Boolean sparse parity under IID sampling and
`LossAtom.zeroOne Bool`. -/
def boolParityWitnessSetup (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    BatchSetup (Fin d → Bool) Bool Bool
      ((Fin d → Bool) → Bool) ((Fin d → Bool) → Bool) n where
  world :=
    { population := uniformOn (Set.univ : Set (Fin d → Bool))
      task := boolParityTask d J }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set (Fin d → Bool))) ⊗ₘ boolParityTask d J) n
  model := fun f x => f x
  algorithm := constAlgo (boolParityTarget d J)
  loss := (LossAtom.zeroOne Bool).evalEReal

theorem parityWitnessSetup_wellPosed (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    (parityWitnessSetup d J n).WellPosed where
  prob_population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin d → ZMod 2)))
    infer_instance
  markov_task := instIsMarkovKernelParityTask d J
  prob_sampling := by
    change IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw
      ((uniformOn (Set.univ : Set (Fin d → ZMod 2))) ⊗ₘ parityTask d J) n)
    unfold StatLean.StatisticalLearning.sampleLaw
    infer_instance
  prob_init := by
    change IsProbabilityMeasure (Measure.dirac (parityTarget d J))
    infer_instance
  prob_stateLaw := fun _ _ => by
    change IsProbabilityMeasure (Measure.dirac (parityTarget d J))
    infer_instance
  meas_stateLaw := fun _ => measurable_const
  meas_params := measurable_id
  nonempty_params := ⟨parityTarget d J⟩
  meas_pointLoss := measurable_of_countable _
  loss_ne_bot := fun o y => LossAtom.evalEReal_ne_bot (LossAtom.zeroOne (ZMod 2)) o y

theorem parityWitnessSetup_learner_props (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    Objective.LossIs (LossAtom.zeroOne (ZMod 2)) (parityWitnessSetup d J n).loss ∧
      Objective.Bounded01 (parityWitnessSetup d J n).loss ∧
      Architecture.FiniteClass (parityWitnessSetup d J n).model ∧
      Architecture.Realizes (parityWitnessSetup d J n).model (parityTarget d J) ∧
      Architecture.SetupPointwiseSeparable (parityWitnessSetup d J n) := by
  have hloss : Objective.LossIs (LossAtom.zeroOne (ZMod 2)) (parityWitnessSetup d J n).loss := rfl
  refine ⟨hloss, hloss.bounded01_of_isBounded01 rfl, (inferInstance : Finite _),
    ⟨parityTarget d J, rfl⟩, ?_⟩
  exact Architecture.PointwiseSeparableClass.of_countable _ _

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for Fixed-Support Sparse Parity**, jointly
witnessing `Bounded01`, `FiniteClass`, and `Realizes (parityTarget d J)`. -/
theorem region_zeroOne_finiteClass_wellPosedWitnessed (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    WellPosedWitnessed
      (region d J (ZMod 2) ((Fin d → ZMod 2) → ZMod 2) ((Fin d → ZMod 2) → ZMod 2) n ∩
        Region.ofLoss Objective.Bounded01 ∩
        Region.ofModel Architecture.FiniteClass ∩
        Region.ofModel (fun m => Architecture.Realizes m (parityTarget d J))) :=
  ⟨parityWitnessSetup d J n,
    ⟨⟨⟨⟨rfl, rfl, rfl⟩,
      (parityWitnessSetup_learner_props d J n).2.1⟩,
      (parityWitnessSetup_learner_props d J n).2.2.1⟩,
      (parityWitnessSetup_learner_props d J n).2.2.2.1⟩,
    parityWitnessSetup_wellPosed d J n⟩

theorem region_wellPosedWitnessed (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    WellPosedWitnessed
      (region d J (ZMod 2) ((Fin d → ZMod 2) → ZMod 2) ((Fin d → ZMod 2) → ZMod 2) n) :=
  (region_zeroOne_finiteClass_wellPosedWitnessed d J n).mono (fun _ hs => hs.1.1.1)

/-- Canonical `k`-element prefix support `{i : Fin d | i.val < k}` whenever `k ≤ d`. -/
def prefixSupport {d k : ℕ} : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => i.val < k

theorem card_prefixSupport {d k : ℕ} (hkd : k ≤ d) :
    (prefixSupport (d := d) (k := k)).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card = (prefixSupport (d := d) (k := k)).card := by
    refine Finset.card_bij (fun (i : Fin k) _ => (⟨i.val, lt_of_lt_of_le i.isLt hkd⟩ : Fin d))
      ?_ ?_ ?_
    · intro i _
      simp [prefixSupport, i.isLt]
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
    · intro j hj
      simp only [prefixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hbij, Finset.card_fin]

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for Unknown-Support `k`-Sparse Parity**
for all `k ≤ d` and `n : ℕ`. -/
theorem kSparseRegion_wellPosedWitnessed {d k : ℕ} (hkd : k ≤ d) (n : ℕ) :
    WellPosedWitnessed
      (kSparseRegion d k (ZMod 2) ((Fin d → ZMod 2) → ZMod 2) ((Fin d → ZMod 2) → ZMod 2) n) :=
  (region_wellPosedWitnessed d (prefixSupport (d := d) (k := k)) n).mono
    (region_subset_kSparseRegion (card_prefixSupport hkd) _ _ _ n)

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for XOR** (`d = 2`, `J = {0, 1}`). -/
theorem xorRegion_wellPosedWitnessed (n : ℕ) :
    WellPosedWitnessed
      (xorRegion (ZMod 2) ((Fin 2 → ZMod 2) → ZMod 2) ((Fin 2 → ZMod 2) → ZMod 2) n) :=
  region_wellPosedWitnessed 2 Finset.univ n

theorem boolParityWitnessSetup_wellPosed (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    (boolParityWitnessSetup d J n).WellPosed where
  prob_population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin d → Bool)))
    infer_instance
  markov_task := instIsMarkovKernelBoolParityTask d J
  prob_sampling := by
    change IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw
      ((uniformOn (Set.univ : Set (Fin d → Bool))) ⊗ₘ boolParityTask d J) n)
    unfold StatLean.StatisticalLearning.sampleLaw
    infer_instance
  prob_init := by
    change IsProbabilityMeasure (Measure.dirac (boolParityTarget d J))
    infer_instance
  prob_stateLaw := fun _ _ => by
    change IsProbabilityMeasure (Measure.dirac (boolParityTarget d J))
    infer_instance
  meas_stateLaw := fun _ => measurable_const
  meas_params := measurable_id
  nonempty_params := ⟨boolParityTarget d J⟩
  meas_pointLoss := measurable_of_countable _
  loss_ne_bot := fun o y => LossAtom.evalEReal_ne_bot (LossAtom.zeroOne Bool) o y

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for Boolean Sparse Parity**. -/
theorem boolRegion_wellPosedWitnessed (d : ℕ) (J : Finset (Fin d)) (n : ℕ) :
    WellPosedWitnessed
      (boolRegion d J Bool ((Fin d → Bool) → Bool) ((Fin d → Bool) → Bool) n) :=
  ⟨boolParityWitnessSetup d J n, ⟨rfl, rfl, rfl⟩, boolParityWitnessSetup_wellPosed d J n⟩

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for Unknown-Support Boolean `k`-Sparse Parity**
for all `k ≤ d` and `n : ℕ`. -/
theorem boolKSparseRegion_wellPosedWitnessed {d k : ℕ} (hkd : k ≤ d) (n : ℕ) :
    WellPosedWitnessed
      (boolKSparseRegion d k Bool ((Fin d → Bool) → Bool) ((Fin d → Bool) → Bool) n) :=
  (boolRegion_wellPosedWitnessed d (prefixSupport (d := d) (k := k)) n).mono
    (boolRegion_subset_boolKSparseRegion (card_prefixSupport hkd) _ _ _ n)

end Witnesses

end OpenTheory.Assumptions.Instances.SparseParity
