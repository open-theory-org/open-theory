import Objects.Setup
import Objects.Objective.LossAtom
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Basic

/-! # Layer 3 Instance Family: Modular Arithmetic (`Assumptions/Instances/ModArith.lean`)

Unifies exact modular addition (`ZMod p`), relabelled modular addition under an unknown token
permutation `π : Equiv.Perm (ZMod p)`, and two-stage folded modular addition (`ZMod p → ZMod q`)
directly on the canonical Layer 2/3 spine (`Objects.BatchSetup`, `Assumptions.Lattice`,
`Assumptions.World.{Population,Task,Sampling}`, `Assumptions.Learner.{Architecture,Objective}`):

* **Exact modular addition** (`addTarget`, `addTask`, `exactRegion`, `exactIIDRegion`):
  proved `Task.Deterministic`, `Task.GroupLaw`, `Task.IsAddHom`, shift `Task.Equivariant`,
  mass-transfer `Task.Invariant`, `Task.KernelInvariant`, and `Population.Probability`;
* **Relabelled modular addition** (`relabelTarget`, `relabelTask`, `relabelRegion`,
  `relabelIIDRegion`): abelian group axioms, Latin-square row/column bijectivity, exact
  orbit–stabilizer characterization `relabelTarget_eq_iff` (`(ZMod p)ˣ` scaling equivalence), and
  lattice embedding `exactRegion_subset_relabelRegion`;
* **Folded modular addition** (`foldMod`, `foldedTarget`, `relabelFoldedTarget`,
  `relabelFoldedTask`, `foldedRegion`, `foldedIIDRegion`): exact 2-stage factorization
  (`Task.FactorsThrough`), regime boundary (`p ≤ q` injective vs. `q ≤ p` surjective), and
  carry-seam non-additivity (`foldedTarget_not_isAddHom`) for primes `q < p`;
* **Tier-A `WellPosedWitnessed` non-vacuity certificates** for every region (`exactRegion`,
  `exactIIDRegion`, `relabelRegion`, `relabelIIDRegion`, `foldedRegion`, `foldedIIDRegion`)
  including joint learner-axis intersections (`LossIs (LossAtom.zeroOne _)`, `Bounded01`,
  `FiniteClass`, `Realizes`, `PointwiseSeparableClass`).

Uses `namespace OpenTheory.Assumptions.Instances.ModArith` for zero collision with legacy
`Assumptions/Instances/{ModularAddition,RelabelledModularAddition,FoldedModularAddition}.lean`. -/

noncomputable section

open MeasureTheory ProbabilityTheory OpenTheory.Objects OpenTheory.Objects.Optimizer
open OpenTheory.Objects.Objective OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open scoped Classical ENNReal

namespace OpenTheory.Assumptions.Instances.ModArith

/-! ## 1. Exact Modular Addition (`ZMod p`) -/

section ExactModAdd

variable (p : ℕ) [NeZero p]

/-- Exact modular addition `(a, b) ↦ a + b` on `ZMod p`. -/
def addTarget (x : ZMod p × ZMod p) : ZMod p :=
  x.1 + x.2

/-- Noiseless Markov task kernel for exact modular addition modulo `p`. -/
def addTask : Kernel (ZMod p × ZMod p) (ZMod p) :=
  Kernel.deterministic (addTarget p) (measurable_of_countable _)

instance instIsMarkovKernelAddTask : IsMarkovKernel (addTask p) := by
  unfold addTask
  infer_instance

theorem addTask_deterministic : Task.Deterministic (addTask p) (addTarget p) :=
  fun x => Kernel.deterministic_apply _ x

omit [NeZero p] in
theorem addTarget_groupLaw : Task.GroupLaw (addTarget p) := rfl

omit [NeZero p] in
/-- Exact modular addition is an abelian group homomorphism `(ZMod p)² →+ ZMod p`. -/
theorem addTarget_isAddHom : Task.IsAddHom (addTarget p) :=
  (addTarget_groupLaw p).isAddHom

omit [NeZero p] in
/-- Translating the first summand translates the label. -/
theorem addTarget_equivariant :
    Task.Equivariant (fun (g : ZMod p) (x : ZMod p × ZMod p) => (x.1 + g, x.2))
      (fun g y => y + g) (addTarget p) := by
  intro g x
  simp only [addTarget]
  ring

omit [NeZero p] in
/-- Shifting `g` from the second summand to the first leaves the sum invariant. -/
theorem addTarget_invariant :
    Task.Invariant (fun (g : ZMod p) (x : ZMod p × ZMod p) => (x.1 + g, x.2 - g)) (addTarget p) := by
  intro g x
  simp only [addTarget]
  ring

theorem addTask_kernelInvariant :
    Task.KernelInvariant (fun (g : ZMod p) (x : ZMod p × ZMod p) => (x.1 + g, x.2 - g))
      (addTask p) :=
  (addTask_deterministic p).kernelInvariant (addTarget_invariant p)

/-- Exact modular addition region with uniform population and guarded without-replacement
sampling (`1 ≤ n ≤ p²`). -/
def exactRegion (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (ZMod p × ZMod p) (ZMod p) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    s.world.task = addTask p ∧
    Sampling.GuardedWithoutReplacement (addTask p) s.sampling}

/-- Exact modular addition region with uniform population and IID sampling. -/
def exactIIDRegion (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (ZMod p × ZMod p) (ZMod p) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    s.world.task = addTask p ∧
    Sampling.IID s.world.dataLaw s.sampling}

theorem exactRegion_subset_uniform (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    exactRegion p O Θ U n ⊆ Region.ofPopulation Population.Uniform :=
  fun _ hs => hs.1

theorem exactRegion_subset_probability (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    exactRegion p O Θ U n ⊆ Region.ofPopulation Population.Probability :=
  fun _ hs => hs.1.probability

theorem exactRegion_subset_withoutReplacement (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    exactRegion p O Θ U n ⊆ Region.ofSampling (Sampling.WithoutReplacement (addTask p)) :=
  fun _ hs => hs.2.2.withoutReplacement

theorem exactIIDRegion_subset_exchangeable (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    exactIIDRegion p O Θ U n ⊆ Region.ofSampling Sampling.Exchangeable := by
  intro s hs
  have hpop : IsProbabilityMeasure s.world.population := hs.1.probability
  have htask : IsMarkovKernel s.world.task := by
    rw [hs.2.1]; exact instIsMarkovKernelAddTask p
  have hdata : IsProbabilityMeasure s.world.dataLaw := by
    unfold World.dataLaw; infer_instance
  exact hs.2.2.exchangeable

end ExactModAdd

/-! ## 2. Relabelled Modular Addition (`Equiv.Perm (ZMod p)`) -/

section RelabelledModAdd

variable {p : ℕ} [NeZero p]

/-- Relabelled modular addition under token permutation `π`:
`(a, b) ↦ π (π.symm a + π.symm b)`. -/
def relabelTarget (π : Equiv.Perm (ZMod p)) (x : ZMod p × ZMod p) : ZMod p :=
  π (π.symm x.1 + π.symm x.2)

/-- Noiseless Markov task kernel for `relabelTarget π`. -/
def relabelTask (π : Equiv.Perm (ZMod p)) : Kernel (ZMod p × ZMod p) (ZMod p) :=
  Kernel.deterministic (relabelTarget π) (measurable_of_countable _)

instance instIsMarkovKernelRelabelTask (π : Equiv.Perm (ZMod p)) :
    IsMarkovKernel (relabelTask π) := by
  unfold relabelTask
  infer_instance

theorem relabelTask_deterministic (π : Equiv.Perm (ZMod p)) :
    Task.Deterministic (relabelTask π) (relabelTarget π) :=
  fun x => Kernel.deterministic_apply _ x

omit [NeZero p] in
theorem relabelTarget_one :
    relabelTarget (1 : Equiv.Perm (ZMod p)) = addTarget p := by
  funext x
  rfl

theorem relabelTask_one :
    relabelTask (1 : Equiv.Perm (ZMod p)) = addTask p := by
  simp only [relabelTask, addTask, relabelTarget_one]

/-- Two relabelled task kernels agree iff their target functions agree. -/
theorem relabelTask_eq_iff {π₁ π₂ : Equiv.Perm (ZMod p)} :
    relabelTask π₁ = relabelTask π₂ ↔ relabelTarget π₁ = relabelTarget π₂ := by
  constructor
  · intro h
    funext x
    have hx : Measure.dirac (relabelTarget π₁ x) = Measure.dirac (relabelTarget π₂ x) := by
      have h1 := congrArg (fun κ : Kernel (ZMod p × ZMod p) (ZMod p) => κ x) h
      simpa [relabelTask, Kernel.deterministic_apply] using h1
    have h2 := congrArg (fun μ : Measure (ZMod p) => μ {relabelTarget π₁ x}) hx
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h2
    by_contra hne
    simp [Ne.symm hne] at h2
  · intro h
    simp [relabelTask, h]

/-- Hypothesis class of all relabelled modular addition operations on `ZMod p`. -/
def relabelHypothesisClass (p : ℕ) [NeZero p] : Set (ZMod p × ZMod p → ZMod p) :=
  Set.range (relabelTarget (p := p))

omit [NeZero p] in
theorem relabelTarget_comm (π : Equiv.Perm (ZMod p)) (a b : ZMod p) :
    relabelTarget π (a, b) = relabelTarget π (b, a) := by
  simp [relabelTarget, add_comm]

omit [NeZero p] in
theorem relabelTarget_assoc (π : Equiv.Perm (ZMod p)) (a b c : ZMod p) :
    relabelTarget π (relabelTarget π (a, b), c) =
      relabelTarget π (a, relabelTarget π (b, c)) := by
  simp [relabelTarget, add_assoc]

omit [NeZero p] in
theorem relabelTarget_zero_left (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    relabelTarget π (π 0, a) = a := by
  simp [relabelTarget]

omit [NeZero p] in
theorem relabelTarget_zero_right (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    relabelTarget π (a, π 0) = a := by
  simp [relabelTarget]

omit [NeZero p] in
theorem relabelTarget_inv_right (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    relabelTarget π (a, π (-π.symm a)) = π 0 := by
  simp [relabelTarget]

theorem relabelTarget_row_bijective (π : Equiv.Perm (ZMod p)) (a : ZMod p) :
    Function.Bijective (fun b => relabelTarget π (a, b)) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    π.symm.injective (add_left_cancel (π.injective h))

theorem relabelTarget_col_bijective (π : Equiv.Perm (ZMod p)) (b : ZMod p) :
    Function.Bijective (fun a => relabelTarget π (a, b)) :=
  (Finite.injective_iff_bijective).mp fun _ _ h =>
    π.symm.injective (add_right_cancel (π.injective h))

private theorem add_map_eq_mul_one {φ : ZMod p → ZMod p}
    (hadd : ∀ x y : ZMod p, φ (x + y) = φ x + φ y) (x : ZMod p) :
    φ x = φ 1 * x := by
  have h0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (φ 0)).symm)
  have hnat : ∀ n : ℕ, φ (n : ZMod p) = (n : ZMod p) * φ 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ k ih => rw [Nat.cast_succ, hadd, ih, add_mul, one_mul]
  have hx := hnat x.val
  rw [ZMod.natCast_zmod_val] at hx
  rw [hx, mul_comm]

/-- **Orbit–Stabilizer Equivalence**: two relabellings induce the same operation iff
`π₂.symm ∘ π₁` is multiplication by a unit `u : (ZMod p)ˣ`. -/
theorem relabelTarget_eq_iff (π₁ π₂ : Equiv.Perm (ZMod p)) :
    relabelTarget π₁ = relabelTarget π₂ ↔
      ∃ u : (ZMod p)ˣ, ∀ x : ZMod p, π₂.symm (π₁ x) = u.val * x := by
  constructor
  · intro h
    let φ : Equiv.Perm (ZMod p) := π₂.symm * π₁
    have hadd : ∀ x y : ZMod p, φ (x + y) = φ x + φ y := by
      intro x y
      have hxy := congrFun h (π₁ x, π₁ y)
      simp only [relabelTarget, Equiv.symm_apply_apply] at hxy
      have hxy' := congrArg π₂.symm hxy
      simpa [φ, Equiv.Perm.mul_apply] using hxy'
    have hlin : ∀ x : ZMod p, φ x = φ 1 * x := add_map_eq_mul_one hadd
    obtain ⟨v, hv⟩ := φ.surjective 1
    have hmul : φ 1 * v = 1 := by rw [← hlin v, hv]
    let u : (ZMod p)ˣ := ⟨φ 1, v, hmul, by rw [mul_comm]; exact hmul⟩
    exact ⟨u, fun x => by simpa [u, φ, Equiv.Perm.mul_apply] using hlin x⟩
  · rintro ⟨u, hu⟩
    funext x
    rcases x with ⟨a, b⟩
    have ha : π₂.symm a = u.val * π₁.symm a := by simpa using hu (π₁.symm a)
    have hb : π₂.symm b = u.val * π₁.symm b := by simpa using hu (π₁.symm b)
    have hab : π₂.symm (π₁ (π₁.symm a + π₁.symm b)) = u.val * (π₁.symm a + π₁.symm b) := hu _
    apply π₂.symm.injective
    simp only [relabelTarget, Equiv.symm_apply_apply]
    rw [ha, hb, hab, mul_add]

/-- Relabelled modular addition region with uniform population and guarded without-replacement
sampling (`1 ≤ n ≤ p²`). -/
def relabelRegion (p : ℕ) [NeZero p] (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (ZMod p × ZMod p) (ZMod p) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    ∃ π : Equiv.Perm (ZMod p), s.world.task = relabelTask π ∧
      Sampling.GuardedWithoutReplacement (relabelTask π) s.sampling}

/-- Relabelled modular addition region with uniform population and IID sampling. -/
def relabelIIDRegion (p : ℕ) [NeZero p] (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (ZMod p × ZMod p) (ZMod p) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    ∃ π : Equiv.Perm (ZMod p), s.world.task = relabelTask π ∧
      Sampling.IID s.world.dataLaw s.sampling}

private theorem labelled_relabelTask_one (p : ℕ) [NeZero p] (n : ℕ) :
    Sampling.labelled (n := n) (relabelTask (p := p) 1) = Sampling.labelled (addTask p) := by
  funext x
  unfold Sampling.labelled
  simp only [relabelTask_one]

/-- Exact modular addition embeds into relabelled modular addition at `π = 1`. -/
theorem exactRegion_subset_relabelRegion (p : ℕ) [NeZero p] (O Θ U : Type*) [MeasurableSpace U]
    (n : ℕ) : exactRegion p O Θ U n ⊆ relabelRegion p O Θ U n := by
  intro s hs
  refine ⟨hs.1, 1, ?_, ?_⟩
  · rw [relabelTask_one]; exact hs.2.1
  · exact
      { withoutReplacement := by
          rw [Sampling.WithoutReplacement, labelled_relabelTask_one]
          exact hs.2.2.withoutReplacement
        pos_n := hs.2.2.pos_n
        le_card := hs.2.2.le_card }

theorem exactIIDRegion_subset_relabelIIDRegion (p : ℕ) [NeZero p] (O Θ U : Type*)
    [MeasurableSpace U] (n : ℕ) :
    exactIIDRegion p O Θ U n ⊆ relabelIIDRegion p O Θ U n := by
  intro s hs
  refine ⟨hs.1, 1, ?_, hs.2.2⟩
  rw [relabelTask_one]; exact hs.2.1

theorem relabelRegion_subset_uniform (p : ℕ) [NeZero p] (O Θ U : Type*) [MeasurableSpace U]
    (n : ℕ) : relabelRegion p O Θ U n ⊆ Region.ofPopulation Population.Uniform :=
  fun _ hs => hs.1

theorem relabelRegion_subset_probability (p : ℕ) [NeZero p] (O Θ U : Type*) [MeasurableSpace U]
    (n : ℕ) : relabelRegion p O Θ U n ⊆ Region.ofPopulation Population.Probability :=
  fun _ hs => hs.1.probability

end RelabelledModAdd

/-! ## 3. Folded Modular Addition (`ZMod p → ZMod q`) -/

section FoldedModAdd

/-- Canonical folding map from `ZMod p` to `ZMod qMod` via canonical representative `s.val ∈ {0, …, p - 1}`. -/
def foldMod (p qMod : ℕ) [NeZero p] [NeZero qMod] (s : ZMod p) : ZMod qMod :=
  (s.val : ZMod qMod)

/-- Two-stage folded modular addition: `(a, b) ↦ ((a + b : ZMod p).val : ZMod qMod)`. -/
def foldedTarget (p qMod : ℕ) [NeZero p] [NeZero qMod] (x : ZMod p × ZMod p) : ZMod qMod :=
  foldMod p qMod (addTarget p x)

/-- Relabelled folded modular addition with input permutation `π_in` and output permutation
`π_out`. -/
def relabelFoldedTarget {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    (x : ZMod p × ZMod p) : ZMod qMod :=
  π_out (foldedTarget p qMod (π_in.symm x.1, π_in.symm x.2))

/-- Noiseless Markov task kernel for `relabelFoldedTarget π_in π_out`. -/
def relabelFoldedTask {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    Kernel (ZMod p × ZMod p) (ZMod qMod) :=
  Kernel.deterministic (relabelFoldedTarget π_in π_out) (measurable_of_countable _)

instance instIsMarkovKernelRelabelFoldedTask {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    IsMarkovKernel (relabelFoldedTask π_in π_out) := by
  unfold relabelFoldedTask
  infer_instance

theorem relabelFoldedTask_deterministic {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    Task.Deterministic (relabelFoldedTask π_in π_out) (relabelFoldedTarget π_in π_out) :=
  fun x => Kernel.deterministic_apply _ x

theorem relabelFoldedTarget_one (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    relabelFoldedTarget (1 : Equiv.Perm (ZMod p)) (1 : Equiv.Perm (ZMod qMod)) =
      foldedTarget p qMod := by
  funext x
  rfl

theorem relabelFoldedTask_eq_iff {p qMod : ℕ} [NeZero p] [NeZero qMod]
    {π_in₁ π_in₂ : Equiv.Perm (ZMod p)} {π_out₁ π_out₂ : Equiv.Perm (ZMod qMod)} :
    relabelFoldedTask π_in₁ π_out₁ = relabelFoldedTask π_in₂ π_out₂ ↔
      relabelFoldedTarget π_in₁ π_out₁ = relabelFoldedTarget π_in₂ π_out₂ := by
  constructor
  · intro h
    funext x
    have hx : Measure.dirac (relabelFoldedTarget π_in₁ π_out₁ x) =
        Measure.dirac (relabelFoldedTarget π_in₂ π_out₂ x) := by
      have h1 := congrArg (fun κ : Kernel (ZMod p × ZMod p) (ZMod qMod) => κ x) h
      simpa [relabelFoldedTask, Kernel.deterministic_apply] using h1
    have h2 := congrArg (fun μ : Measure (ZMod qMod) => μ {relabelFoldedTarget π_in₁ π_out₁ x}) hx
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h2
    by_contra hne
    simp [Ne.symm hne] at h2
  · intro h
    simp [relabelFoldedTask, h]

/-- Finite hypothesis class of all input/output relabellings of `foldedTarget p qMod`. -/
def foldedHypothesisClass (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    Set (ZMod p × ZMod p → ZMod qMod) :=
  Set.range (fun pair : Equiv.Perm (ZMod p) × Equiv.Perm (ZMod qMod) =>
    relabelFoldedTarget pair.1 pair.2)

theorem foldedTarget_factorsThrough_addTarget (p qMod : ℕ) [NeZero p] [NeZero qMod] :
    Task.FactorsThrough (foldedTarget p qMod) (addTarget p) :=
  ⟨foldMod p qMod, rfl⟩

theorem relabelFoldedTarget_factorsThrough_relabelTarget {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) :
    Task.FactorsThrough (relabelFoldedTarget π_in π_out) (relabelTarget π_in) := by
  refine ⟨π_out ∘ foldMod p qMod ∘ π_in.symm, ?_⟩
  funext x
  simp [relabelFoldedTarget, foldedTarget, addTarget, relabelTarget]

theorem foldedTarget_comm (p qMod : ℕ) [NeZero p] [NeZero qMod] (a b : ZMod p) :
    foldedTarget p qMod (a, b) = foldedTarget p qMod (b, a) := by
  simp [foldedTarget, addTarget, add_comm]

theorem relabelFoldedTarget_comm {p qMod : ℕ} [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (a b : ZMod p) :
    relabelFoldedTarget π_in π_out (a, b) = relabelFoldedTarget π_in π_out (b, a) := by
  simp [relabelFoldedTarget, foldedTarget_comm]

/-- Regime boundary: when `p ≤ qMod`, `foldMod p qMod` is injective (degenerate second modulus). -/
theorem foldMod_injective_of_le (p qMod : ℕ) [NeZero p] [NeZero qMod] (hpq : p ≤ qMod) :
    Function.Injective (foldMod p qMod) := by
  intro s₁ s₂ h
  have hval : (s₁.val : ZMod qMod).val = (s₂.val : ZMod qMod).val := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have h1 : s₁.val < qMod := lt_of_lt_of_le (ZMod.val_lt s₁) hpq
  have h2 : s₂.val < qMod := lt_of_lt_of_le (ZMod.val_lt s₂) hpq
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
  exact ZMod.val_injective p hval

/-- When `qMod ≤ p`, `foldMod p qMod` is surjective onto `ZMod qMod`. -/
theorem foldMod_surjective_of_le (p qMod : ℕ) [NeZero p] [NeZero qMod] (hqp : qMod ≤ p) :
    Function.Surjective (foldMod p qMod) := by
  intro y
  refine ⟨(y.val : ZMod p), ?_⟩
  unfold foldMod
  have hlt : y.val < p := lt_of_lt_of_le (ZMod.val_lt y) hqp
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

/-- **Carry-Seam Symmetry Breaking**: for distinct primes `qMod < p`, `foldedTarget p qMod` is NOT
an additive homomorphism (`¬ Task.IsAddHom`), contrasting sharply with exact modular addition
(`addTarget_isAddHom`). -/
theorem foldedTarget_not_isAddHom (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (hp : Nat.Prime p) (hq : Nat.Prime qMod) (hqp : qMod < p) :
    ¬ Task.IsAddHom (foldedTarget p qMod) := by
  rintro ⟨φ, hφ⟩
  have hndvd : ¬ (qMod ∣ p) := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd qMod hdvd with h1 | hself
    · exact hq.ne_one h1
    · exact Nat.ne_of_lt hqp hself
  have h1p : 1 < p := by have := hq.two_le; omega
  have hadd := φ.map_add (((p - 1 : ℕ) : ZMod p), (0 : ZMod p)) ((1 : ZMod p), (0 : ZMod p))
  rw [hφ] at hadd
  have hsum : ((p - 1 : ℕ) : ZMod p) + (1 : ZMod p) = 0 := by
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    calc ((p - 1 : ℕ) : ZMod p) + (1 : ZMod p)
        = (((p - 1) + 1 : ℕ) : ZMod p) := by push_cast; rfl
      _ = (p : ZMod p) := by rw [h1]
      _ = 0 := ZMod.natCast_self p
  have hlhs : foldedTarget p qMod ((((p - 1 : ℕ) : ZMod p), (0 : ZMod p)) +
      ((1 : ZMod p), (0 : ZMod p))) = 0 := by
    change foldedTarget p qMod (((p - 1 : ℕ) : ZMod p) + 1, 0 + 0) = 0
    simp [foldedTarget, addTarget, foldMod, hsum]
  have hval_pm1 : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hval_1 : ((1 : ZMod p)).val = 1 := by
    have hcast : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by norm_num
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt h1p]
  have hrhs : foldedTarget p qMod (((p - 1 : ℕ) : ZMod p), 0) +
      foldedTarget p qMod ((1 : ZMod p), 0) = (p : ZMod qMod) := by
    simp only [foldedTarget, addTarget, add_zero, foldMod, hval_pm1, hval_1]
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    calc ((p - 1 : ℕ) : ZMod qMod) + ((1 : ℕ) : ZMod qMod)
        = (((p - 1) + 1 : ℕ) : ZMod qMod) := by push_cast; rfl
      _ = (p : ZMod qMod) := by rw [h1]
  rw [hlhs, hrhs] at hadd
  exact hndvd ((ZMod.natCast_eq_zero_iff p qMod).mp hadd.symm)

/-- Folded modular addition region with uniform population and guarded without-replacement
sampling (`1 ≤ n ≤ p²`). -/
def foldedRegion (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (ZMod p × ZMod p) (ZMod qMod) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out) s.sampling}

/-- Folded modular addition region with uniform population and IID sampling. -/
def foldedIIDRegion (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    BatchRegion (ZMod p × ZMod p) (ZMod qMod) O Θ U n :=
  {s | Population.Uniform s.world.population ∧
    ∃ (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)),
      s.world.task = relabelFoldedTask π_in π_out ∧
      Sampling.IID s.world.dataLaw s.sampling}

theorem foldedRegion_subset_uniform (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    foldedRegion p qMod O Θ U n ⊆ Region.ofPopulation Population.Uniform :=
  fun _ hs => hs.1

theorem foldedRegion_subset_probability (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (O Θ U : Type*) [MeasurableSpace U] (n : ℕ) :
    foldedRegion p qMod O Θ U n ⊆ Region.ofPopulation Population.Probability :=
  fun _ hs => hs.1.probability

end FoldedModAdd

/-! ## 4. Tier-A `WellPosedWitnessed` Non-Vacuity Certificates -/

section Witnesses

/-- Constant trivial algorithm staying at fixed initial parameter `θ₀`. -/
def constantBatchAlgorithm {D Θ : Type*} [MeasurableSpace Θ] (θ₀ : Θ) :
    Algorithm ℕ D Θ Θ where
  init := Measure.dirac θ₀
  stateLaw := fun _ _ => Measure.dirac θ₀
  stateLaw_zero := fun _ => rfl
  params := id

/-- Canonical `BatchSetup` witness for relabelled modular addition (`π = 1` recovers exact
modular addition) under guarded without-replacement sampling and `LossAtom.zeroOne`. -/
def relabelWitnessSetup (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p)
      (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n where
  world :=
    { population := uniformOn (Set.univ : Set (ZMod p × ZMod p))
      task := relabelTask π }
  sampling :=
    (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}).bind
      (Sampling.labelled (relabelTask π))
  model := fun f x => f x
  algorithm := constantBatchAlgorithm (relabelTarget π)
  loss := (LossAtom.zeroOne (ZMod p)).evalEReal

/-- Canonical `BatchSetup` witness for relabelled modular addition under IID sampling. -/
def relabelIIDWitnessSetup (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p)
      (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n where
  world :=
    { population := uniformOn (Set.univ : Set (ZMod p × ZMod p))
      task := relabelTask π }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelTask π) n
  model := fun f x => f x
  algorithm := constantBatchAlgorithm (relabelTarget π)
  loss := (LossAtom.zeroOne (ZMod p)).evalEReal

/-- Canonical `BatchSetup` witness for folded modular addition under guarded without-replacement
sampling and `LossAtom.zeroOne`. -/
def foldedWitnessSetup (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (n : ℕ) :
    BatchSetup (ZMod p × ZMod p) (ZMod qMod) (ZMod qMod)
      (ZMod p × ZMod p → ZMod qMod) (ZMod p × ZMod p → ZMod qMod) n where
  world :=
    { population := uniformOn (Set.univ : Set (ZMod p × ZMod p))
      task := relabelFoldedTask π_in π_out }
  sampling :=
    (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}).bind
      (Sampling.labelled (relabelFoldedTask π_in π_out))
  model := fun f x => f x
  algorithm := constantBatchAlgorithm (relabelFoldedTarget π_in π_out)
  loss := (LossAtom.zeroOne (ZMod qMod)).evalEReal

/-- Canonical `BatchSetup` witness for folded modular addition under IID sampling. -/
def foldedIIDWitnessSetup (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (n : ℕ) :
    BatchSetup (ZMod p × ZMod p) (ZMod qMod) (ZMod qMod)
      (ZMod p × ZMod p → ZMod qMod) (ZMod p × ZMod p → ZMod qMod) n where
  world :=
    { population := uniformOn (Set.univ : Set (ZMod p × ZMod p))
      task := relabelFoldedTask π_in π_out }
  sampling := StatLean.StatisticalLearning.sampleLaw
    ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask π_in π_out) n
  model := fun f x => f x
  algorithm := constantBatchAlgorithm (relabelFoldedTarget π_in π_out)
  loss := (LossAtom.zeroOne (ZMod qMod)).evalEReal

private theorem card_zmod_prod (p : ℕ) [NeZero p] :
    Fintype.card (ZMod p × ZMod p) = p * p := by
  rw [Fintype.card_prod, ZMod.card]

theorem relabelWitnessSetup_guardedWithoutReplacement (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    Sampling.GuardedWithoutReplacement (relabelTask π)
      (relabelWitnessSetup p π n).sampling where
  withoutReplacement := rfl
  pos_n := hn1
  le_card := by rw [card_zmod_prod]; exact hn2

theorem relabelWitnessSetup_wellPosed (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    (relabelWitnessSetup p π n).WellPosed where
  prob_population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    infer_instance
  markov_task := instIsMarkovKernelRelabelTask π
  prob_sampling :=
    (relabelWitnessSetup_guardedWithoutReplacement p π hn1 hn2).isProbabilityMeasure
  prob_init := by
    change IsProbabilityMeasure (Measure.dirac (relabelTarget π))
    infer_instance
  prob_stateLaw := fun _ _ => by
    change IsProbabilityMeasure (Measure.dirac (relabelTarget π))
    infer_instance
  meas_stateLaw := fun _ => measurable_const
  meas_params := measurable_id
  nonempty_params := ⟨relabelTarget π⟩
  meas_pointLoss := measurable_of_countable _
  loss_ne_bot := fun o y => LossAtom.evalEReal_ne_bot (LossAtom.zeroOne (ZMod p)) o y

theorem relabelWitnessSetup_learner_props (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    Objective.LossIs (LossAtom.zeroOne (ZMod p)) (relabelWitnessSetup p π n).loss ∧
      Objective.Bounded01 (relabelWitnessSetup p π n).loss ∧
      Architecture.FiniteClass (relabelWitnessSetup p π n).model ∧
      Architecture.Realizes (relabelWitnessSetup p π n).model (relabelTarget π) ∧
      Architecture.SetupPointwiseSeparable (relabelWitnessSetup p π n) := by
  have hloss : Objective.LossIs (LossAtom.zeroOne (ZMod p)) (relabelWitnessSetup p π n).loss := rfl
  refine ⟨hloss, hloss.bounded01_of_isBounded01 rfl, (inferInstance : Finite _),
    ⟨relabelTarget π, rfl⟩, ?_⟩
  exact Architecture.PointwiseSeparableClass.of_countable _ _

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for Exact Modular Addition** (`1 ≤ n ≤ p²`),
jointly witnessing `Bounded01`, `FiniteClass`, and `Realizes (addTarget p)`. -/
theorem exactRegion_zeroOne_finiteClass_wellPosedWitnessed (p : ℕ) [NeZero p]
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    WellPosedWitnessed
      (exactRegion p (ZMod p) (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n ∩
        Region.ofLoss Objective.Bounded01 ∩
        Region.ofModel Architecture.FiniteClass ∩
        Region.ofModel (fun m => Architecture.Realizes m (addTarget p))) := by
  refine ⟨relabelWitnessSetup p 1 n, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
    relabelWitnessSetup_wellPosed p 1 hn1 hn2⟩
  · have hgw := relabelWitnessSetup_guardedWithoutReplacement p 1 hn1 hn2
    refine ⟨rfl, relabelTask_one, ?_⟩
    exact
      { withoutReplacement := by
          rw [Sampling.WithoutReplacement, ← labelled_relabelTask_one]
          exact hgw.withoutReplacement
        pos_n := hgw.pos_n
        le_card := hgw.le_card }
  · exact (relabelWitnessSetup_learner_props p 1 n).2.1
  · exact (relabelWitnessSetup_learner_props p 1 n).2.2.1
  · rw [← relabelTarget_one]
    exact (relabelWitnessSetup_learner_props p 1 n).2.2.2.1

theorem exactRegion_wellPosedWitnessed (p : ℕ) [NeZero p]
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    WellPosedWitnessed
      (exactRegion p (ZMod p) (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n) :=
  (exactRegion_zeroOne_finiteClass_wellPosedWitnessed p hn1 hn2).mono
    (fun _ hs => hs.1.1.1)

theorem relabelRegion_wellPosedWitnessed (p : ℕ) [NeZero p]
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    WellPosedWitnessed
      (relabelRegion p (ZMod p) (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n) :=
  (exactRegion_wellPosedWitnessed p hn1 hn2).mono
    (exactRegion_subset_relabelRegion p _ _ _ n)

theorem relabelIIDWitnessSetup_wellPosed (p : ℕ) [NeZero p]
    (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    (relabelIIDWitnessSetup p π n).WellPosed where
  prob_population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    infer_instance
  markov_task := instIsMarkovKernelRelabelTask π
  prob_sampling := by
    change IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw
      ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelTask π) n)
    unfold StatLean.StatisticalLearning.sampleLaw
    infer_instance
  prob_init := by
    change IsProbabilityMeasure (Measure.dirac (relabelTarget π))
    infer_instance
  prob_stateLaw := fun _ _ => by
    change IsProbabilityMeasure (Measure.dirac (relabelTarget π))
    infer_instance
  meas_stateLaw := fun _ => measurable_const
  meas_params := measurable_id
  nonempty_params := ⟨relabelTarget π⟩
  meas_pointLoss := measurable_of_countable _
  loss_ne_bot := fun o y => LossAtom.evalEReal_ne_bot (LossAtom.zeroOne (ZMod p)) o y

theorem exactIIDRegion_wellPosedWitnessed (p : ℕ) [NeZero p] (n : ℕ) :
    WellPosedWitnessed
      (exactIIDRegion p (ZMod p) (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n) :=
  ⟨relabelIIDWitnessSetup p 1 n, ⟨rfl, relabelTask_one, rfl⟩,
    relabelIIDWitnessSetup_wellPosed p 1 n⟩

theorem relabelIIDRegion_wellPosedWitnessed (p : ℕ) [NeZero p] (n : ℕ) :
    WellPosedWitnessed
      (relabelIIDRegion p (ZMod p) (ZMod p × ZMod p → ZMod p) (ZMod p × ZMod p → ZMod p) n) :=
  (exactIIDRegion_wellPosedWitnessed p n).mono
    (exactIIDRegion_subset_relabelIIDRegion p _ _ _ n)

theorem foldedWitnessSetup_guardedWithoutReplacement (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    Sampling.GuardedWithoutReplacement (relabelFoldedTask π_in π_out)
      (foldedWitnessSetup p qMod π_in π_out n).sampling where
  withoutReplacement := rfl
  pos_n := hn1
  le_card := by rw [card_zmod_prod]; exact hn2

theorem foldedWitnessSetup_wellPosed (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod))
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    (foldedWitnessSetup p qMod π_in π_out n).WellPosed where
  prob_population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    infer_instance
  markov_task := instIsMarkovKernelRelabelFoldedTask π_in π_out
  prob_sampling :=
    (foldedWitnessSetup_guardedWithoutReplacement p qMod π_in π_out hn1 hn2).isProbabilityMeasure
  prob_init := by
    change IsProbabilityMeasure (Measure.dirac (relabelFoldedTarget π_in π_out))
    infer_instance
  prob_stateLaw := fun _ _ => by
    change IsProbabilityMeasure (Measure.dirac (relabelFoldedTarget π_in π_out))
    infer_instance
  meas_stateLaw := fun _ => measurable_const
  meas_params := measurable_id
  nonempty_params := ⟨relabelFoldedTarget π_in π_out⟩
  meas_pointLoss := measurable_of_countable _
  loss_ne_bot := fun o y => LossAtom.evalEReal_ne_bot (LossAtom.zeroOne (ZMod qMod)) o y

theorem foldedWitnessSetup_learner_props (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (n : ℕ) :
    Objective.LossIs (LossAtom.zeroOne (ZMod qMod)) (foldedWitnessSetup p qMod π_in π_out n).loss ∧
      Objective.Bounded01 (foldedWitnessSetup p qMod π_in π_out n).loss ∧
      Architecture.FiniteClass (foldedWitnessSetup p qMod π_in π_out n).model ∧
      Architecture.Realizes (foldedWitnessSetup p qMod π_in π_out n).model
        (relabelFoldedTarget π_in π_out) ∧
      Architecture.SetupPointwiseSeparable (foldedWitnessSetup p qMod π_in π_out n) := by
  have hloss : Objective.LossIs (LossAtom.zeroOne (ZMod qMod))
      (foldedWitnessSetup p qMod π_in π_out n).loss := rfl
  refine ⟨hloss, hloss.bounded01_of_isBounded01 rfl, (inferInstance : Finite _),
    ⟨relabelFoldedTarget π_in π_out, rfl⟩, ?_⟩
  exact Architecture.PointwiseSeparableClass.of_countable _ _

/-- **Tier-A Non-Vacuity (`WellPosedWitnessed`) for Folded Modular Addition** (`1 ≤ n ≤ p²`),
jointly witnessing `Bounded01`, `FiniteClass`, and `Realizes (foldedTarget p qMod)`. -/
theorem foldedRegion_zeroOne_finiteClass_wellPosedWitnessed (p qMod : ℕ) [NeZero p] [NeZero qMod]
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    WellPosedWitnessed
      (foldedRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
          (ZMod p × ZMod p → ZMod qMod) n ∩
        Region.ofLoss Objective.Bounded01 ∩
        Region.ofModel Architecture.FiniteClass ∩
        Region.ofModel (fun m => Architecture.Realizes m (foldedTarget p qMod))) := by
  refine ⟨foldedWitnessSetup p qMod 1 1 n, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩,
    foldedWitnessSetup_wellPosed p qMod 1 1 hn1 hn2⟩
  · exact ⟨rfl, 1, 1, rfl, foldedWitnessSetup_guardedWithoutReplacement p qMod 1 1 hn1 hn2⟩
  · exact (foldedWitnessSetup_learner_props p qMod 1 1 n).2.1
  · exact (foldedWitnessSetup_learner_props p qMod 1 1 n).2.2.1
  · rw [← relabelFoldedTarget_one p qMod]
    exact (foldedWitnessSetup_learner_props p qMod 1 1 n).2.2.2.1

theorem foldedRegion_wellPosedWitnessed (p qMod : ℕ) [NeZero p] [NeZero qMod]
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ p * p) :
    WellPosedWitnessed
      (foldedRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
        (ZMod p × ZMod p → ZMod qMod) n) :=
  (foldedRegion_zeroOne_finiteClass_wellPosedWitnessed p qMod hn1 hn2).mono
    (fun _ hs => hs.1.1.1)

theorem foldedIIDWitnessSetup_wellPosed (p qMod : ℕ) [NeZero p] [NeZero qMod]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod qMod)) (n : ℕ) :
    (foldedIIDWitnessSetup p qMod π_in π_out n).WellPosed where
  prob_population := by
    change IsProbabilityMeasure (uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    infer_instance
  markov_task := instIsMarkovKernelRelabelFoldedTask π_in π_out
  prob_sampling := by
    change IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw
      ((uniformOn (Set.univ : Set (ZMod p × ZMod p))) ⊗ₘ relabelFoldedTask π_in π_out) n)
    unfold StatLean.StatisticalLearning.sampleLaw
    infer_instance
  prob_init := by
    change IsProbabilityMeasure (Measure.dirac (relabelFoldedTarget π_in π_out))
    infer_instance
  prob_stateLaw := fun _ _ => by
    change IsProbabilityMeasure (Measure.dirac (relabelFoldedTarget π_in π_out))
    infer_instance
  meas_stateLaw := fun _ => measurable_const
  meas_params := measurable_id
  nonempty_params := ⟨relabelFoldedTarget π_in π_out⟩
  meas_pointLoss := measurable_of_countable _
  loss_ne_bot := fun o y => LossAtom.evalEReal_ne_bot (LossAtom.zeroOne (ZMod qMod)) o y

theorem foldedIIDRegion_wellPosedWitnessed (p qMod : ℕ) [NeZero p] [NeZero qMod] (n : ℕ) :
    WellPosedWitnessed
      (foldedIIDRegion p qMod (ZMod qMod) (ZMod p × ZMod p → ZMod qMod)
        (ZMod p × ZMod p → ZMod qMod) n) :=
  ⟨foldedIIDWitnessSetup p qMod 1 1 n, ⟨rfl, 1, 1, rfl, rfl⟩,
    foldedIIDWitnessSetup_wellPosed p qMod 1 1 n⟩

end Witnesses

end OpenTheory.Assumptions.Instances.ModArith
