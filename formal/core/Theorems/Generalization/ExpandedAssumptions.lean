import Foundations.Probability.Hypergeometric
import Foundations.Probability.TotalVariation
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Theorems.Generalization.WithoutReplacement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic

/-! # Expanded Assumption Families: Abelian Groups, Adversarial Online Regret, & Block/β-Mixing

Layer 5 (`Theorems.Generalization.ExpandedAssumptions`) formalizes three expanded assumption
families directly on Layer 1–4 primitives (`Objects.{BatchSetup,StreamSetup,AdvOnlineSetup,
Derived,Metrics}`, `Assumptions.World.{Task,Sampling}`, `Assumptions.Learner.Objective`,
`Foundations.Probability.{Hypergeometric,TotalVariation}`, `Theorems.Generalization.WithoutReplacement`,
and `Problems.{Taxonomy,Guarantees,Dominance}`):

1. **General Finite Abelian Groups `G` (Unifying `ZMod p`, `ZMod p₁ × ZMod p₂`, & XOR `(ZMod 2)^d`)**:
   `relabelGroupTarget`, `relabelGroupTask`, `groupHypothesisClass`, `groupTargetStabilizer`,
   `group_relabelTarget_eq_iff`, `group_stabilizer_equiv_addAut`, `card_groupHypothesisClass`,
   `group_not_identifiable_perm`, `group_withoutReplacement_pac_bound`, plus Boolean hypercube
   XOR (`Fin d → ZMod 2`) and product group (`ZMod p₁ × ZMod p₂`) instantiations.
2. **Online / Streaming & Adversarial Regret on `Objects.AdvOnlineSetup` & `Objects.StreamSetup`**:
   multiclass Halving / Majority learner (`halvingVersionSpace`, `halvingPredict`, `halvingLearner`),
   exact mistake bound `2 ^ M ≤ |H|` and `M ≤ Nat.log 2 |H|` (`halving_mistake_bound`), grounded on
   `Objects.Derived.{seqRegret, worstCaseRegret, minimaxRegret}` (`halving_advOnline_worstCaseRegret_le`,
   `halving_streamSetup_regret_le`), and adaptive-adversary shattering lower bound
   (`adversarial_online_mistake_lower_bound`, `adversarial_online_minimaxRegret_ge`).
3. **Non-IID Dependent / Block-Mixing & `β`-Mixing Sampling**:
   `BlockSubsampledLaw` (aliased as `BlockIndependent`) and `BetaMixing`, exact equivalence to
   `Sampling.IID` at `τ = 1`, implication from `Sampling.MDependent (τ - 1)`, strict non-IID
   separation via `blockCorrelatedLaw`, finite-class generalization bounds with effective sample
   size `n_eff = n / τ` (`blockMixing_finite_class_zero_empRisk_bound`,
   `betaMixing_finite_class_zero_empRisk_bound`), and `BatchSetup`-grounded bounds
   (`blockMixing_setup_finite_class_bound`, `betaMixing_setup_finite_class_bound`).
4. **First-Class `TheoremFamily` & Kernel-Checked `Dominates` Chain**:
   * `betaMixing_dominates_blockIndependent` (`β = 0` specialization),
   * `blockIndependent_dominates_mDependent` (`MDependent (τ - 1)` with common marginals),
   * `blockIndependent_dominates_iid` (`τ = 1` specialization),
   * `halvingAdvOnlineRegretFamily` and `adversarialMinimaxRegretLowerFamily`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open OpenTheory.Foundations.Probability.Hypergeometric
open OpenTheory.Probability
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Learner OpenTheory.Problems
open OpenTheory.Theorems.Generalization.WithoutReplacement
open scoped Classical ENNReal

namespace OpenTheory.Theorems.Generalization.ExpandedAssumptions

/-! ## Section 1: General Finite Abelian Groups `G` (Cyclic, Product, & Boolean Hypercube XOR) -/

section GeneralAbelianGroups

/-- Canonical `Fintype` instance on `AddAut G` for any finite abelian group `G`, obtained via the
injective forgetful map into `Equiv.Perm G`. -/
noncomputable instance instFintypeAddAut {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype (AddAut G) :=
  @Fintype.ofFinite (AddAut G)
    (Finite.of_injective (fun φ : AddAut G => (φ.toEquiv : Equiv.Perm G))
      (fun _ _ h => AddEquiv.ext fun x => Equiv.congr_fun h x))

/-- Relabelled group addition on any abelian group `G`: apply `π.symm`, add in `G`, and relabel
back via `π`. -/
def relabelGroupTarget {G : Type*} [AddCommGroup G] (π : Equiv.Perm G) (x : G × G) : G :=
  π (π.symm x.1 + π.symm x.2)

/-- Noiseless deterministic task kernel for `relabelGroupTarget π` on a finite measurable group `G`. -/
def relabelGroupTask {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (π : Equiv.Perm G) : Kernel (G × G) G :=
  Kernel.deterministic (relabelGroupTarget π) (measurable_of_countable _)

instance instIsMarkovKernelRelabelGroupTask {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (π : Equiv.Perm G) :
    IsMarkovKernel (relabelGroupTask π) := by
  unfold relabelGroupTask
  infer_instance

theorem relabelGroupTask_deterministic {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (π : Equiv.Perm G) :
    Task.Deterministic (relabelGroupTask π) (relabelGroupTarget π) :=
  fun x => Kernel.deterministic_apply _ x

theorem relabelGroupTask_eq_iff {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {π₁ π₂ : Equiv.Perm G} :
    relabelGroupTask π₁ = relabelGroupTask π₂ ↔
      relabelGroupTarget π₁ = relabelGroupTarget π₂ := by
  constructor
  · intro h
    funext x
    have hx : Measure.dirac (relabelGroupTarget π₁ x) = Measure.dirac (relabelGroupTarget π₂ x) := by
      have h1 := congrArg (fun κ : Kernel (G × G) G => κ x) h
      simpa [relabelGroupTask, Kernel.deterministic_apply] using h1
    have h2 := congrArg (fun μ : Measure G => μ {relabelGroupTarget π₁ x}) hx
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, ↓reduceIte] at h2
    by_contra hne
    simp [Ne.symm hne] at h2
  · intro h
    simp [relabelGroupTask, h]

/-- The hypothesis class of all relabelled group addition tables on `G`. -/
def groupHypothesisClass (G : Type*) [AddCommGroup G] : Set (G × G → G) :=
  Set.range (relabelGroupTarget (G := G))

/-- The finite hypothesis class `groupHypothesisClass G` as a `Finset`. -/
def groupHypothesisFinset (G : Type*) [AddCommGroup G] [Fintype G] : Finset (G × G → G) :=
  Finset.univ.image (relabelGroupTarget (G := G))

theorem mem_groupHypothesisFinset {G : Type*} [AddCommGroup G] [Fintype G] (f : G × G → G) :
    f ∈ groupHypothesisFinset G ↔ f ∈ groupHypothesisClass G := by
  simp [groupHypothesisFinset, groupHypothesisClass, Set.mem_range]

theorem relabelGroupTarget_one {G : Type*} [AddCommGroup G] :
    relabelGroupTarget (1 : Equiv.Perm G) = fun x => x.1 + x.2 := by
  funext x
  rfl

theorem relabelGroupTarget_mul {G : Type*} [AddCommGroup G]
    (σ π : Equiv.Perm G) (x : G × G) :
    relabelGroupTarget (σ * π) x = σ (relabelGroupTarget π (σ.symm x.1, σ.symm x.2)) :=
  rfl

theorem relabelGroupTarget_comm {G : Type*} [AddCommGroup G] (π : Equiv.Perm G) (a b : G) :
    relabelGroupTarget π (a, b) = relabelGroupTarget π (b, a) := by
  simp [relabelGroupTarget, add_comm]

theorem relabelGroupTarget_assoc {G : Type*} [AddCommGroup G] (π : Equiv.Perm G) (a b c : G) :
    relabelGroupTarget π (relabelGroupTarget π (a, b), c) =
      relabelGroupTarget π (a, relabelGroupTarget π (b, c)) := by
  simp [relabelGroupTarget, add_assoc]

/-- **Exact Orbit–Stabilizer Equivalence for Any Abelian Group `G`:**
two relabellings `π₁, π₂ ∈ Equiv.Perm G` induce the exact same group table if and only if
`π₂.symm * π₁` is an additive group automorphism `φ : AddAut G`. -/
theorem group_relabelTarget_eq_iff {G : Type*} [AddCommGroup G] (π₁ π₂ : Equiv.Perm G) :
    relabelGroupTarget π₁ = relabelGroupTarget π₂ ↔
      ∃ φ : AddAut G, π₂.symm * π₁ = φ.toEquiv := by
  constructor
  · intro h
    let ψ : Equiv.Perm G := π₂.symm * π₁
    have hadd : ∀ x y : G, ψ (x + y) = ψ x + ψ y := by
      intro x y
      have hxy := congrFun h (π₁ x, π₁ y)
      simp only [relabelGroupTarget, Equiv.symm_apply_apply] at hxy
      have hxy' := congrArg π₂.symm hxy
      simpa [ψ, Equiv.Perm.mul_apply] using hxy'
    exact ⟨{ toEquiv := ψ, map_add' := hadd }, rfl⟩
  · rintro ⟨φ, hφ⟩
    funext x
    rcases x with ⟨a, b⟩
    have hpt : ∀ z : G, π₂.symm (π₁ z) = φ z := fun z =>
      Equiv.congr_fun hφ z
    have ha : π₂.symm a = φ (π₁.symm a) := by
      simpa using hpt (π₁.symm a)
    have hb : π₂.symm b = φ (π₁.symm b) := by
      simpa using hpt (π₁.symm b)
    have hab : π₂.symm (π₁ (π₁.symm a + π₁.symm b)) = φ (π₁.symm a + π₁.symm b) :=
      hpt _
    apply π₂.symm.injective
    simp only [relabelGroupTarget, Equiv.symm_apply_apply]
    rw [hab, map_add, ← ha, ← hb]

/-- The stabilizer subgroup of the unlabelled group table `relabelGroupTarget 1` inside
`Equiv.Perm G`. -/
def groupTargetStabilizer (G : Type*) [AddCommGroup G] : Subgroup (Equiv.Perm G) where
  carrier := {σ | relabelGroupTarget σ = relabelGroupTarget 1}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    rw [Set.mem_ofPred_eq, group_relabelTarget_eq_iff] at hσ hτ ⊢
    obtain ⟨φ, hφ⟩ := hσ
    obtain ⟨ψ, hψ⟩ := hτ
    have hσ' : σ = φ.toEquiv := Equiv.ext fun x => Equiv.congr_fun hφ x
    have hτ' : τ = ψ.toEquiv := Equiv.ext fun x => Equiv.congr_fun hψ x
    refine ⟨ψ.trans φ, ?_⟩
    rw [hσ', hτ']
    ext x
    rfl
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq, group_relabelTarget_eq_iff] at hσ ⊢
    obtain ⟨φ, hφ⟩ := hσ
    have hσ' : σ = φ.toEquiv := Equiv.ext fun x => Equiv.congr_fun hφ x
    refine ⟨φ.symm, ?_⟩
    rw [hσ']
    ext x
    rfl

/-- **Exact Stabilizer Group Isomorphism:** for every abelian group `G`, the stabilizer subgroup
`groupTargetStabilizer G` is canonically isomorphic to `Multiplicative (AddAut G)`. -/
def group_stabilizer_equiv_addAut (G : Type*) [AddCommGroup G] :
    groupTargetStabilizer G ≃* Multiplicative (AddAut G) where
  toFun σ := Multiplicative.ofAdd
    { toEquiv := σ.1
      map_add' := fun x y => by
        have h := congrFun σ.2 (σ.1 x, σ.1 y)
        change σ.1 (σ.1.symm (σ.1 x) + σ.1.symm (σ.1 y)) = σ.1 x + σ.1 y at h
        simpa using h }
  invFun φ :=
    ⟨(Multiplicative.toAdd φ).toEquiv, by
      funext x
      rcases x with ⟨a, b⟩
      change (Multiplicative.toAdd φ) ((Multiplicative.toAdd φ).symm a +
          (Multiplicative.toAdd φ).symm b) = a + b
      rw [map_add, (Multiplicative.toAdd φ).apply_symm_apply,
        (Multiplicative.toAdd φ).apply_symm_apply]⟩
  left_inv σ := by
    ext x
    rfl
  right_inv φ := by
    apply Multiplicative.toAdd.injective
    ext x
    rfl
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    ext x
    rfl

/-- Every fiber of `π ↦ relabelGroupTarget π` has exact cardinality `Fintype.card (AddAut G)`. -/
theorem card_fiber_relabelGroupTarget {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Equiv.Perm G) :
    (Finset.univ.filter (fun σ : Equiv.Perm G => relabelGroupTarget σ = relabelGroupTarget π)).card =
      Fintype.card (AddAut G) := by
  rw [← Finset.card_univ (α := AddAut G)]
  symm
  refine Finset.card_bij (fun (φ : AddAut G) _ => π * φ.toEquiv) ?_ ?_ ?_
  · intro φ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [group_relabelTarget_eq_iff]
    exact ⟨φ, by ext x; simp [Equiv.Perm.mul_apply]⟩
  · intro φ₁ _ φ₂ _ h
    have hEq : φ₁.toEquiv = φ₂.toEquiv := mul_left_cancel h
    exact AddEquiv.ext fun x => Equiv.congr_fun hEq x
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨φ, hφ⟩ := (group_relabelTarget_eq_iff σ π).mp hσ.2
    refine ⟨φ, Finset.mem_univ _, Equiv.ext fun x => ?_⟩
    have hx := Equiv.congr_fun hφ x
    apply π.symm.injective
    simpa [Equiv.Perm.mul_apply] using hx.symm

/-- **Exact Orbit–Stabilizer Theorem for Any Finite Abelian Group `G`:**
`Nat.card (groupHypothesisClass G) * Fintype.card (AddAut G) = (Fintype.card G).factorial`. -/
theorem card_groupHypothesisClass (G : Type*) [AddCommGroup G] [Fintype G] :
    Nat.card (groupHypothesisClass G) * Fintype.card (AddAut G) = (Fintype.card G).factorial := by
  have himg : (groupHypothesisFinset G).card = Nat.card (groupHypothesisClass G) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simpa using mem_groupHypothesisFinset f
  have hfib : (Finset.univ : Finset (Equiv.Perm G)).card =
      ∑ f ∈ groupHypothesisFinset G,
        (Finset.univ.filter (fun σ : Equiv.Perm G => relabelGroupTarget σ = f)).card :=
    Finset.card_eq_sum_card_image (relabelGroupTarget (G := G)) Finset.univ
  have hsum : ∑ f ∈ groupHypothesisFinset G,
        (Finset.univ.filter (fun σ : Equiv.Perm G => relabelGroupTarget σ = f)).card =
      (groupHypothesisFinset G).card * Fintype.card (AddAut G) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp hf
    exact card_fiber_relabelGroupTarget π
  have hperm : (Finset.univ : Finset (Equiv.Perm G)).card = (Fintype.card G).factorial := by
    rw [Finset.card_univ, Fintype.card_perm]
  rw [← himg, ← hsum, ← hfib, hperm]

theorem card_groupHypothesisClass_div (G : Type*) [AddCommGroup G] [Fintype G] :
    Nat.card (groupHypothesisClass G) = (Fintype.card G).factorial / Fintype.card (AddAut G) := by
  have hpos : 0 < Fintype.card (AddAut G) := Fintype.card_pos_iff.mpr ⟨AddEquiv.refl G⟩
  rw [← card_groupHypothesisClass G, Nat.mul_div_cancel _ hpos]

theorem card_groupHypothesisFinset (G : Type*) [AddCommGroup G] [Fintype G] :
    (groupHypothesisFinset G).card = (Fintype.card G).factorial / Fintype.card (AddAut G) := by
  have himg : (groupHypothesisFinset G).card = Nat.card (groupHypothesisClass G) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simpa using mem_groupHypothesisFinset f
  rw [himg, card_groupHypothesisClass_div G]

/-- **Non-Identifiability of `π` for Any Abelian Group with `|Aut G| ≥ 2`:**
whenever `AddAut G` has at least two elements, distinct permutations induce the exact same
group table. -/
theorem group_not_identifiable_perm (G : Type*) [AddCommGroup G] [Fintype G]
    (hcard : 2 ≤ Fintype.card (AddAut G)) :
    ∃ π₁ π₂ : Equiv.Perm G, π₁ ≠ π₂ ∧ relabelGroupTarget π₁ = relabelGroupTarget π₂ := by
  have hlt : 1 < Fintype.card (AddAut G) := by omega
  obtain ⟨φ, hφne⟩ := Fintype.exists_ne_of_one_lt_card hlt (AddEquiv.refl G)
  refine ⟨φ.toEquiv, 1, ?_, ?_⟩
  · intro heq
    apply hφne
    ext x
    exact Equiv.congr_fun heq x
  · rw [group_relabelTarget_eq_iff]
    exact ⟨φ, by ext x; rfl⟩

/-- Negation witness corollary: whenever `G` is not of exponent 2 (`∃ g : G, g + g ≠ 0`),
negation `x ↦ -x` is a non-trivial automorphism, so `2 ≤ |Aut G|` and `π` is non-identifiable. -/
theorem group_not_identifiable_perm_of_exists_add_self_ne_zero (G : Type*) [AddCommGroup G]
    [Fintype G] (hex : ∃ g : G, g + g ≠ 0) :
    2 ≤ Fintype.card (AddAut G) ∧
      ∃ π₁ π₂ : Equiv.Perm G, π₁ ≠ π₂ ∧ relabelGroupTarget π₁ = relabelGroupTarget π₂ := by
  obtain ⟨g, hg⟩ := hex
  let negAut : AddAut G :=
    { toEquiv := Equiv.neg G
      map_add' := fun x y => neg_add x y }
  have hne : negAut ≠ AddEquiv.refl G := by
    intro h
    have hval : -g = g := congrArg (fun ψ : AddAut G => ψ g) h
    apply hg
    calc g + g = g + (-g) := by conv_rhs => rw [hval]
      _ = 0 := add_neg_cancel g
  have hcard : 2 ≤ Fintype.card (AddAut G) := by
    have hpair : ({negAut, AddEquiv.refl G} : Finset (AddAut G)).card = 2 :=
      Finset.card_pair hne
    calc 2 = ({negAut, AddEquiv.refl G} : Finset (AddAut G)).card := hpair.symm
      _ ≤ (Finset.univ : Finset (AddAut G)).card := Finset.card_le_univ _
      _ = Fintype.card (AddAut G) := Finset.card_univ
  exact ⟨hcard, group_not_identifiable_perm G hcard⟩

/-- **Reusable `WithoutReplacement` Finite-Class PAC Bound for Any Finite Abelian Group `G`:**
for any `1 ≤ n ≤ |G|²`, `ε : ℝ`, and `WithoutReplacement` sample law, the probability that any
hypothesis in `groupHypothesisClass G` fits the sample with population risk `> ε` is at most
`(|G|! / |Aut G|) * exp (-n * ε)`. -/
theorem group_withoutReplacement_pac_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (π : Equiv.Perm G) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ Fintype.card G * Fintype.card G)
    {S : BatchSampling (G × G) G n}
    (hS : Sampling.WithoutReplacement (relabelGroupTask π) S)
    (ε : ℝ) :
    S {d | ∃ f ∈ groupHypothesisClass G, (∀ i, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelGroupTarget π)} ≤
      ENNReal.ofReal
        ((((Fintype.card G).factorial / Fintype.card (AddAut G) : ℕ) : ℝ) *
          Real.exp (-(n : ℝ) * ε)) := by
  have hnX : n ≤ Fintype.card (G × G) := by
    rw [Fintype.card_prod]
    exact hn2
  have hEq :
      {d : Fin n → (G × G) × G | ∃ f ∈ groupHypothesisClass G,
          (∀ i, f (d i).1 = (d i).2) ∧ ε < disagreeFrac f (relabelGroupTarget π)} =
      {d : Fin n → (G × G) × G | ∃ f ∈ groupHypothesisFinset G,
          (∀ i, f (d i).1 = (d i).2) ∧ ε < disagreeFrac f (relabelGroupTarget π)} := by
    ext d
    simp only [Set.mem_ofPred_eq, mem_groupHypothesisFinset]
  rw [hEq, ← card_groupHypothesisFinset G]
  exact withoutReplacement_finite_class_zero_empRisk_bound hn1 hnX
    (relabelGroupTask_deterministic π) hS (groupHypothesisFinset G) ε

/-! ### Concrete Instantiation 1: Boolean Hypercube / Multi-Bit XOR (`Fin d → ZMod 2`) -/

theorem xorHypercube_card (d : ℕ) :
    Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem xorHypercube_add_self (d : ℕ) (x : Fin d → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> decide

theorem xorHypercube_relabelTarget_one_eq_xor (d : ℕ) (x y : Fin d → ZMod 2) (i : Fin d) :
    relabelGroupTarget (1 : Equiv.Perm (Fin d → ZMod 2)) (x, y) i =
      if x i = y i then 0 else 1 := by
  change x i + y i = if x i = y i then 0 else 1
  generalize x i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> decide

/-- Coordinate permutation `σ : Equiv.Perm (Fin d)` acting as an additive automorphism of
`Fin d → ZMod 2`. -/
def coordPermAddAut (d : ℕ) (σ : Equiv.Perm (Fin d)) : AddAut (Fin d → ZMod 2) where
  toFun v i := v (σ i)
  invFun v i := v (σ.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := by funext i; rfl

theorem coordPermAddAut_injective (d : ℕ) : Function.Injective (coordPermAddAut d) := by
  intro σ₁ σ₂ h
  ext k
  let e : Fin d → ZMod 2 := fun i => if i = σ₁ k then 1 else 0
  have he := congrArg (fun (φ : AddAut (Fin d → ZMod 2)) => φ e k) h
  change (if σ₁ k = σ₁ k then (1 : ZMod 2) else 0) = (if σ₂ k = σ₁ k then 1 else 0) at he
  simp only [↓reduceIte] at he
  by_contra hne
  have hne' : σ₂ k ≠ σ₁ k := fun hEq => hne (congrArg Fin.val hEq.symm)
  simp only [hne', ↓reduceIte] at he
  exact one_ne_zero he

theorem xorHypercube_aut_card_ge_factorial (d : ℕ) :
    d.factorial ≤ Fintype.card (AddAut (Fin d → ZMod 2)) := by
  have hle := Fintype.card_le_of_injective (coordPermAddAut d) (coordPermAddAut_injective d)
  simpa [Fintype.card_perm, Fintype.card_fin] using hle

/-- **Boolean Hypercube XOR Non-Identifiability (`d ≥ 2`).** -/
theorem xorHypercube_not_identifiable_perm {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ Fintype.card (AddAut (Fin d → ZMod 2)) ∧
      ∃ π₁ π₂ : Equiv.Perm (Fin d → ZMod 2),
        π₁ ≠ π₂ ∧ relabelGroupTarget π₁ = relabelGroupTarget π₂ := by
  have h2fac : 2 ≤ d.factorial := by
    have h := Nat.factorial_le hd
    simpa using h
  have hcard : 2 ≤ Fintype.card (AddAut (Fin d → ZMod 2)) :=
    h2fac.trans (xorHypercube_aut_card_ge_factorial d)
  exact ⟨hcard, group_not_identifiable_perm (Fin d → ZMod 2) hcard⟩

/-! ### Concrete Instantiation 2: Product Abelian Group (`ZMod p₁ × ZMod p₂`) -/

theorem prodZMod_card (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Fintype.card (ZMod p₁ × ZMod p₂) = p₁ * p₂ := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

/-- Componentwise unit multiplication `(u₁, u₂) ∈ (ZMod p₁)ˣ × (ZMod p₂)ˣ` as an additive
automorphism of `ZMod p₁ × ZMod p₂`. -/
def prodUnitAddAut {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (u : (ZMod p₁)ˣ × (ZMod p₂)ˣ) : AddAut (ZMod p₁ × ZMod p₂) :=
  AddEquiv.prodCongr
    { toFun := fun x => u.1.val * x
      invFun := fun x => u.1⁻¹.val * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := fun x y => mul_add _ x y }
    { toFun := fun x => u.2.val * x
      invFun := fun x => u.2⁻¹.val * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := fun x y => mul_add _ x y }

theorem prodUnitAddAut_injective (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Function.Injective (prodUnitAddAut (p₁ := p₁) (p₂ := p₂)) := by
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h
  have h1 := congrArg (fun (φ : AddAut (ZMod p₁ × ZMod p₂)) => (φ (1, 0)).1) h
  have h2 := congrArg (fun (φ : AddAut (ZMod p₁ × ZMod p₂)) => (φ (0, 1)).2) h
  change u₁.val * 1 = v₁.val * 1 at h1
  change u₂.val * 1 = v₂.val * 1 at h2
  rw [mul_one, mul_one] at h1 h2
  exact Prod.ext (Units.ext h1) (Units.ext h2)

theorem prodZMod_aut_card_ge_totient (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Nat.totient p₁ * Nat.totient p₂ ≤ Fintype.card (AddAut (ZMod p₁ × ZMod p₂)) := by
  have hle := Fintype.card_le_of_injective (prodUnitAddAut (p₁ := p₁) (p₂ := p₂))
    (prodUnitAddAut_injective p₁ p₂)
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hle
  exact hle

theorem card_prodZMod_hypothesisClass_mul_le (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Nat.card (groupHypothesisClass (ZMod p₁ × ZMod p₂)) *
        (Nat.totient p₁ * Nat.totient p₂) ≤
      (p₁ * p₂).factorial := by
  calc Nat.card (groupHypothesisClass (ZMod p₁ × ZMod p₂)) *
          (Nat.totient p₁ * Nat.totient p₂)
      ≤ Nat.card (groupHypothesisClass (ZMod p₁ × ZMod p₂)) *
          Fintype.card (AddAut (ZMod p₁ × ZMod p₂)) :=
        Nat.mul_le_mul_left _ (prodZMod_aut_card_ge_totient p₁ p₂)
    _ = (p₁ * p₂).factorial := by
        rw [card_groupHypothesisClass, prodZMod_card]

end GeneralAbelianGroups

/-! ## Section 2: Online / Streaming & Adversarial Regret (`AdvOnlineSetup` & `StreamSetup`) -/

section OnlineAdversarial

variable {X Y : Type*}

/-- Version space at round `t`: all hypotheses in `H` consistent with the observed history `hist`. -/
def halvingVersionSpace (H : Finset (X → Y)) {t : ℕ} (hist : Fin t → X × Y) :
    Finset (X → Y) :=
  H.filter (fun h => ∀ i : Fin t, h (hist i).1 = (hist i).2)

/-- Vote count for label `y` on input `x` among hypotheses in version space `V`. -/
def versionSpaceVotes (V : Finset (X → Y)) (x : X) (y : Y) : ℕ :=
  (V.filter (fun h => h x = y)).card

/-- Plurality / majority vote prediction of a version space `V` on input `x`, falling back to
`defaultH x` when `V` is empty. -/
def halvingPredict (defaultH : X → Y) (V : Finset (X → Y)) (x : X) : Y :=
  if hV : V.Nonempty then
    (Finset.exists_max_image (V.image (fun h => h x)) (versionSpaceVotes V x)
      (hV.image _)).choose
  else defaultH x

/-- Causal online Halving / Majority learner mapping round `t` and history `hist : Fin t → X × Y`
to the predictor `x ↦ halvingPredict h₀ (halvingVersionSpace H hist) x`. -/
def halvingLearner (H : Finset (X → Y)) (hH : H.Nonempty) :
    (t : ℕ) → (Fin t → X × Y) → (X → Y) :=
  fun _ hist x => halvingPredict hH.choose (halvingVersionSpace H hist) x

/-- Total number of prediction mistakes made by a causal online learner `L` on sequence `seq`. -/
def onlineMistakeCount (L : (t : ℕ) → (Fin t → X × Y) → (X → Y))
    {T : ℕ} (seq : Fin T → X × Y) : ℕ :=
  (Finset.univ.filter (fun t : Fin T =>
    L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
      (seq t).2)).card

/-- Realizable adversarial online learning setup (`Objects.AdvOnlineSetup`) for a finite class `H`
under `EReal`-valued `0-1` mistake loss. -/
def realizableAdvOnlineSetup (H : Finset (X → Y)) : AdvOnlineSetup X Y Y (X → Y) where
  model f x := f x
  loss o y := ((if o = y then (0 : ℝ) else 1 : ℝ) : EReal)
  admissibleSeqs T := {seq | ∃ h ∈ H, ∀ t : Fin T, h (seq t).1 = (seq t).2}
  comparatorClass := (H : Set (X → Y))

/-- Cumulative real loss of a causal online learner `L` on a trajectory `ω : ℕ → X × Y` of an
`Objects.StreamSetup`. -/
def streamCumLoss {O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : StreamSetup X Y O Θ U) (L : (t : ℕ) → (Fin t → X × Y) → Θ)
    (ω : ℕ → X × Y) (T : ℕ) : ℝ :=
  ∑ t : Fin T, pointLossReal s (L t.val (fun i : Fin t.val => ω i.val)) (ω t.val)

/-- Cumulative comparator loss of a fixed parameter `θ` on a trajectory `ω` of a `StreamSetup`. -/
def streamComparatorLoss {O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : StreamSetup X Y O Θ U) (ω : ℕ → X × Y) (T : ℕ) (θ : Θ) : ℝ :=
  ∑ t : Fin T, pointLossReal s θ (ω t.val)

/-- Realized `T`-round streaming regret of causal learner `L` against comparator `θ`. -/
def streamRegret {O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (s : StreamSetup X Y O Θ U) (L : (t : ℕ) → (Fin t → X × Y) → Θ)
    (ω : ℕ → X × Y) (T : ℕ) (θ : Θ) : ℝ :=
  streamCumLoss s L ω T - streamComparatorLoss s ω T θ

/-- **Core Halving Shrinkage Lemma:** whenever `V` is nonempty and `y ≠ halvingPredict defaultH V x`,
filtering `V` to hypotheses consistent with `(x, y)` shrinks `V` by at least a factor of `2`:
`2 * |{h ∈ V | h x = y}| ≤ |V|`. -/
theorem halvingPredict_mistake_shrinks (defaultH : X → Y) {V : Finset (X → Y)}
    (hV : V.Nonempty) (x : X) {y : Y} (hne : halvingPredict defaultH V x ≠ y) :
    2 * (V.filter (fun h => h x = y)).card ≤ V.card := by
  let yHat : Y := halvingPredict defaultH V x
  have hyHat_eq : yHat =
      (Finset.exists_max_image (V.image (fun h => h x)) (versionSpaceVotes V x)
        (hV.image _)).choose := by
    simp [yHat, halvingPredict, hV]
  have hmax : ∀ z ∈ V.image (fun h => h x),
      versionSpaceVotes V x z ≤ versionSpaceVotes V x yHat := by
    rw [hyHat_eq]
    exact (Finset.exists_max_image (V.image (fun h => h x)) (versionSpaceVotes V x)
      (hV.image _)).choose_spec.2
  have hvote_le : (V.filter (fun h => h x = y)).card ≤ (V.filter (fun h => h x = yHat)).card := by
    by_cases hymem : y ∈ V.image (fun h => h x)
    · exact hmax y hymem
    · have hempty : V.filter (fun h => h x = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh hEq
        exact hymem (Finset.mem_image.mpr ⟨h, hh, hEq⟩)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hdisj : Disjoint (V.filter (fun h => h x = y)) (V.filter (fun h => h x = yHat)) := by
    rw [Finset.disjoint_filter]
    intro h _ h1 h2
    exact hne (h2.symm.trans h1)
  have hsub : (V.filter (fun h => h x = y)) ∪ (V.filter (fun h => h x = yHat)) ⊆ V :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_union :
      (V.filter (fun h => h x = y)).card + (V.filter (fun h => h x = yHat)).card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

/-- **Adversarial Halving Mistake Bound:** on every realizable sequence `seq : Fin T → X × Y`
(zero IID assumption, arbitrary adversary), the Halving algorithm makes
`M = onlineMistakeCount (halvingLearner H hH) seq` mistakes satisfying
`2 ^ M ≤ H.card` and `M ≤ Nat.log 2 H.card`. -/
theorem halving_mistake_bound (H : Finset (X → Y)) (hH : H.Nonempty)
    {T : ℕ} (seq : Fin T → X × Y)
    (hreal : ∃ hstar ∈ H, ∀ t : Fin T, hstar (seq t).1 = (seq t).2) :
    2 ^ onlineMistakeCount (halvingLearner H hH) seq ≤ H.card ∧
      onlineMistakeCount (halvingLearner H hH) seq ≤ Nat.log 2 H.card := by
  obtain ⟨hstar, hhstarH, hhstar_fit⟩ := hreal
  have hinv : ∀ k : ℕ, (hk : k ≤ T) →
      2 ^ onlineMistakeCount (halvingLearner H hH)
          (fun i : Fin k => seq ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) *
        (halvingVersionSpace H
          (fun i : Fin k => seq ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).card ≤ H.card := by
    intro k
    induction k with
    | zero =>
      intro _
      have hM0 : onlineMistakeCount (halvingLearner H hH)
          (fun i : Fin 0 => seq ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le T)⟩) = 0 := by
        simp [onlineMistakeCount]
      have hV0 : halvingVersionSpace H
          (fun i : Fin 0 => seq ⟨i.val, lt_of_lt_of_le i.isLt (Nat.zero_le T)⟩) = H := by
        ext h
        simp [halvingVersionSpace]
      rw [hM0, hV0]
      simp
    | succ m ih =>
      intro hm1
      have hm : m ≤ T := Nat.le_of_succ_le hm1
      have ih' := ih hm
      let pref_m : Fin m → X × Y := fun i => seq ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      let pref_s : Fin (m + 1) → X × Y := fun i => seq ⟨i.val, lt_of_lt_of_le i.isLt hm1⟩
      let x_m : X := (seq ⟨m, hm1⟩).1
      let y_m : Y := (seq ⟨m, hm1⟩).2
      have hV_step : halvingVersionSpace H pref_s =
          (halvingVersionSpace H pref_m).filter (fun h => h x_m = y_m) := by
        ext h
        simp only [halvingVersionSpace, Finset.mem_filter, pref_s, pref_m, x_m, y_m]
        constructor
        · rintro ⟨hh, hall⟩
          refine ⟨⟨hh, fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩, hall ⟨m, Nat.lt_succ_self m⟩⟩
        · rintro ⟨⟨hh, hall⟩, hlast⟩
          refine ⟨hh, fun i => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
          · exact hall ⟨i.val, hlt⟩
          · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
            rw [hi]
            exact hlast
      have hV_nonempty : (halvingVersionSpace H pref_m).Nonempty := by
        refine ⟨hstar, Finset.mem_filter.mpr ⟨hhstarH, fun i => hhstar_fit _⟩⟩
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      have hM_step : onlineMistakeCount (halvingLearner H hH) pref_s =
          onlineMistakeCount (halvingLearner H hH) pref_m +
            if halvingLearner H hH m pref_m x_m ≠ y_m then 1 else 0 := by
        unfold onlineMistakeCount
        let P : Fin (m + 1) → Prop := fun t =>
          halvingLearner H hH t.val
            (fun i : Fin t.val => pref_s ⟨i.val, lt_trans i.isLt t.isLt⟩) (pref_s t).1 ≠ (pref_s t).2
        let Q : Fin m → Prop := fun t =>
          halvingLearner H hH t.val
            (fun i : Fin t.val => pref_m ⟨i.val, lt_trans i.isLt t.isLt⟩) (pref_m t).1 ≠ (pref_m t).2
        change (Finset.univ.filter P).card = (Finset.univ.filter Q).card +
          if halvingLearner H hH m pref_m x_m ≠ y_m then 1 else 0
        have hsplit : (Finset.univ.filter P).card =
            ((Finset.univ.filter P).filter (fun t : Fin (m + 1) => t ≠ last)).card +
            ((Finset.univ.filter P).filter (fun t : Fin (m + 1) => t = last)).card := by
          have h := (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P)
            (p := fun t : Fin (m + 1) => t = last)).symm
          exact h.trans (Nat.add_comm _ _)
        rw [hsplit]
        congr 1
        · refine Finset.card_bij (fun (t : Fin (m + 1)) ht =>
              ⟨t.val, by
                have hne : t ≠ last := (Finset.mem_filter.mp ht).2
                have hlt : t.val < m + 1 := t.isLt
                have hval : t.val ≠ m := fun hv => hne (Fin.ext hv)
                omega⟩) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hPt : P t := (Finset.mem_filter.mp ht.1).2
            simpa [P, Q, pref_s, pref_m] using hPt
          · intro t₁ _ t₂ _ hEq
            exact Fin.ext (Fin.mk.inj hEq)
          · intro t ht
            refine ⟨⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, ?_, Fin.ext rfl⟩
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa [P, Q, pref_s, pref_m] using ht.2
            · intro hEq
              have hv := congrArg Fin.val hEq
              dsimp only [last] at hv
              omega
        · have hPlast : P last ↔ halvingLearner H hH m pref_m x_m ≠ y_m := Iff.rfl
          split_ifs with hmis
          · have hsing : (Finset.univ.filter P).filter (fun t : Fin (m + 1) => t = last) = {last} := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hPlast.mpr hmis, h⟩⟩
            rw [hsing, Finset.card_singleton]
          · have hempty : (Finset.univ.filter P).filter (fun t : Fin (m + 1) => t = last) = ∅ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨hPt, rfl⟩
              exact hmis (hPlast.mp hPt)
            rw [hempty, Finset.card_empty]
      change 2 ^ onlineMistakeCount (halvingLearner H hH) pref_s *
          (halvingVersionSpace H pref_s).card ≤ H.card
      rw [hM_step, hV_step]
      split_ifs with hmis
      · rw [pow_succ, mul_assoc]
        have hshrink : 2 * ((halvingVersionSpace H pref_m).filter (fun h => h x_m = y_m)).card ≤
            (halvingVersionSpace H pref_m).card :=
          halvingPredict_mistake_shrinks hH.choose hV_nonempty x_m hmis
        calc 2 ^ onlineMistakeCount (halvingLearner H hH) pref_m *
              (2 * ((halvingVersionSpace H pref_m).filter (fun h => h x_m = y_m)).card)
            ≤ 2 ^ onlineMistakeCount (halvingLearner H hH) pref_m *
                (halvingVersionSpace H pref_m).card :=
              Nat.mul_le_mul_left _ hshrink
          _ ≤ H.card := ih'
      · rw [add_zero]
        calc 2 ^ onlineMistakeCount (halvingLearner H hH) pref_m *
              ((halvingVersionSpace H pref_m).filter (fun h => h x_m = y_m)).card
            ≤ 2 ^ onlineMistakeCount (halvingLearner H hH) pref_m *
                (halvingVersionSpace H pref_m).card :=
              Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
          _ ≤ H.card := ih'
  have hT := hinv T le_rfl
  have h1V : 1 ≤ (halvingVersionSpace H seq).card :=
    Finset.card_pos.mpr ⟨hstar, Finset.mem_filter.mpr ⟨hhstarH, hhstar_fit⟩⟩
  have hpow : 2 ^ onlineMistakeCount (halvingLearner H hH) seq ≤ H.card := by
    calc 2 ^ onlineMistakeCount (halvingLearner H hH) seq
        = 2 ^ onlineMistakeCount (halvingLearner H hH) seq * 1 := (mul_one _).symm
      _ ≤ 2 ^ onlineMistakeCount (halvingLearner H hH) seq * (halvingVersionSpace H seq).card :=
          Nat.mul_le_mul_left _ h1V
      _ ≤ H.card := hT
  exact ⟨hpow, Nat.le_log_of_pow_le (by norm_num) hpow⟩

/-- Exact link between `onlineMistakeCount` and `Objects.Derived.seqRegret` on `AdvOnlineSetup`. -/
theorem realizableAdvOnlineSetup_seqRegret_le_mistakeCount (H : Finset (X → Y))
    (L : (t : ℕ) → (Fin t → X × Y) → (X → Y)) {T : ℕ} (seq : Fin T → X × Y) (θ : X → Y) :
    seqRegret (realizableAdvOnlineSetup H) L T seq θ ≤ (onlineMistakeCount L seq : ℝ) := by
  unfold seqRegret realizableAdvOnlineSetup onlineMistakeCount
  dsimp only
  simp only [EReal.toReal_coe]
  have hcomp_nn : (0 : ℝ) ≤ ∑ t : Fin T, (if θ (seq t).1 = (seq t).2 then (0 : ℝ) else 1) :=
    Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
  have hsum_eq :
      (∑ t : Fin T,
          if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 = (seq t).2
          then (0 : ℝ) else 1) =
        ((Finset.univ.filter (fun t : Fin T =>
          L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
            (seq t).2)).card : ℝ) := by
    have hpt : ∀ t : Fin T,
        (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 = (seq t).2
          then (0 : ℝ) else 1) =
        (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠ (seq t).2
          then (1 : ℝ) else 0) := by
      intro t
      by_cases h : L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
          (seq t).2 <;> simp [h]
    simp_rw [hpt, Finset.sum_boole]
  linarith

/-- **`Objects.AdvOnlineSetup` Worst-Case Regret Upper Bound:** the Halving algorithm achieves
worst-case adversarial regret at most `Nat.log 2 H.card` over every horizon `T`. -/
theorem halving_advOnline_worstCaseRegret_le (H : Finset (X → Y)) (hH : H.Nonempty) (T : ℕ) :
    worstCaseRegret (realizableAdvOnlineSetup H) (halvingLearner H hH) T ≤
      ENNReal.ofReal (Nat.log 2 H.card : ℝ) := by
  unfold worstCaseRegret
  refine iSup₂_le fun seq hseq => iSup₂_le fun θ _ => ENNReal.ofReal_le_ofReal ?_
  have h1 := realizableAdvOnlineSetup_seqRegret_le_mistakeCount H (halvingLearner H hH) seq θ
  have h2 : (onlineMistakeCount (halvingLearner H hH) seq : ℝ) ≤ (Nat.log 2 H.card : ℝ) := by
    exact_mod_cast (halving_mistake_bound H hH seq hseq).2
  exact h1.trans h2

/-- **`Objects.StreamSetup` Realizable Regret Upper Bound:** any `StreamSetup` using `halvingLearner`
and `Objective.ZeroOne` loss achieves cumulative loss and regret at most `Nat.log 2 H.card` on
every realizable stream trajectory `ω : ℕ → X × Y`. -/
theorem halving_streamSetup_regret_le {U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [DecidableEq Y]
    (H : Finset (X → Y)) (hH : H.Nonempty)
    (s : StreamSetup X Y Y (X → Y) U)
    (hmodel : s.model = fun f x => f x)
    (hloss : Objective.ZeroOne s.loss)
    (ω : ℕ → X × Y) (T : ℕ)
    (hreal : ∃ hstar ∈ H, ∀ t : Fin T, hstar (ω t.val).1 = (ω t.val).2)
    (θ : X → Y) :
    streamCumLoss s (halvingLearner H hH) ω T ≤ (Nat.log 2 H.card : ℝ) ∧
      streamRegret s (halvingLearner H hH) ω T θ ≤ (Nat.log 2 H.card : ℝ) := by
  let seq : Fin T → X × Y := fun t => ω t.val
  have hbound := (halving_mistake_bound H hH seq hreal).2
  have hpoint : ∀ (f : X → Y) (z : X × Y),
      pointLossReal s f z = if f z.1 = z.2 then (0 : ℝ) else 1 := by
    intro f z
    unfold Objective.ZeroOne at hloss
    simp [pointLossReal, pointLoss, hmodel, hloss]
  have hcum : streamCumLoss s (halvingLearner H hH) ω T =
      (onlineMistakeCount (halvingLearner H hH) seq : ℝ) := by
    unfold streamCumLoss onlineMistakeCount
    simp_rw [hpoint]
    have hpt : ∀ t : Fin T,
        (if halvingLearner H hH t.val (fun i : Fin t.val => ω i.val) (ω t.val).1 = (ω t.val).2
          then (0 : ℝ) else 1) =
        (if halvingLearner H hH t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩)
            (seq t).1 ≠ (seq t).2 then (1 : ℝ) else 0) := by
      intro t
      by_cases h : halvingLearner H hH t.val (fun i : Fin t.val => ω i.val) (ω t.val).1 =
          (ω t.val).2 <;> simp [seq, h]
    simp_rw [hpt, Finset.sum_boole]
    exact congrArg (fun S : Finset (Fin T) => (S.card : ℝ)) (by ext t; simp)
  have hcomp_nn : (0 : ℝ) ≤ streamComparatorLoss s ω T θ := by
    unfold streamComparatorLoss
    simp_rw [hpoint]
    exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
  have hle : streamCumLoss s (halvingLearner H hH) ω T ≤ (Nat.log 2 H.card : ℝ) := by
    rw [hcum]
    exact_mod_cast hbound
  exact ⟨hle, by unfold streamRegret; linarith⟩

/-- **General Adversarial Online Mistake Lower Bound via Shattering:**
for any concept class `H : Set (X → Y)` shattering `d` inputs `pts : Fin d → X` with respect to
distinct label pairs `pair : Fin d → Y × Y`, every deterministic causal online learner `L` suffers
`onlineMistakeCount L seq = d` on an explicitly constructed realizable adversarial sequence. -/
theorem adversarial_online_mistake_lower_bound (H : Set (X → Y)) {d : ℕ}
    (pts : Fin d → X) (pair : Fin d → Y × Y)
    (hne : ∀ i : Fin d, (pair i).1 ≠ (pair i).2)
    (hshat : ∀ b : Fin d → Bool, ∃ h ∈ H,
      ∀ i : Fin d, h (pts i) = if b i then (pair i).2 else (pair i).1)
    (L : (t : ℕ) → (Fin t → X × Y) → (X → Y)) :
    ∃ seq : Fin d → X × Y,
      (∃ h ∈ H, ∀ t : Fin d, h (seq t).1 = (seq t).2) ∧
      onlineMistakeCount L seq = d := by
  have hbuild : ∀ k : ℕ, (hk : k ≤ d) →
      ∃ (seq : Fin k → X × Y) (b : Fin k → Bool),
        (∀ t : Fin k, (seq t).1 = pts ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) ∧
        (∀ t : Fin k, (seq t).2 =
          if b t then (pair ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).2
          else (pair ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).1) ∧
        (∀ t : Fin k,
          L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
            (seq t).2) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    | succ m ih =>
      intro hm1
      obtain ⟨seq_m, b_m, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hm1)
      let idx : Fin d := ⟨m, hm1⟩
      let pred : Y := L m seq_m (pts idx)
      let b_new : Bool := decide (pred = (pair idx).1)
      let y_new : Y := if b_new then (pair idx).2 else (pair idx).1
      have hmis_new : pred ≠ y_new := by
        by_cases hp : pred = (pair idx).1
        · simp only [y_new, b_new, hp, decide_true, ↓reduceIte]
          exact hne idx
        · simp only [y_new, b_new, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hp
      let seq_s : Fin (m + 1) → X × Y := fun t =>
        if ht : t.val < m then seq_m ⟨t.val, ht⟩ else (pts idx, y_new)
      let b_s : Fin (m + 1) → Bool := fun t =>
        if ht : t.val < m then b_m ⟨t.val, ht⟩ else b_new
      refine ⟨seq_s, b_s, ?_, ?_, ?_⟩
      · intro t
        by_cases ht : t.val < m
        · simp only [seq_s, ht, ↓reduceDIte]
          exact h1 ⟨t.val, ht⟩
        · have htm : t.val = m := by omega
          simp only [seq_s, ht, ↓reduceDIte]
          congr 1
          exact Fin.ext htm.symm
      · intro t
        by_cases ht : t.val < m
        · simp only [seq_s, b_s, ht, ↓reduceDIte]
          exact h2 ⟨t.val, ht⟩
        · have htm : t.val = m := by omega
          have hidx : (⟨t.val, lt_of_lt_of_le t.isLt hm1⟩ : Fin d) = idx := Fin.ext htm
          simp only [seq_s, b_s, ht, ↓reduceDIte, hidx, y_new]
      · intro t
        by_cases ht : t.val < m
        · have hpref : (fun i : Fin t.val => seq_s ⟨i.val, lt_trans i.isLt t.isLt⟩) =
              (fun i : Fin t.val => seq_m ⟨i.val, lt_trans i.isLt ht⟩) := by
            funext i
            have hi : i.val < m := lt_trans i.isLt ht
            simp [seq_s, hi]
          simp only [seq_s, ht, ↓reduceDIte]
          rw [hpref]
          exact h3 ⟨t.val, ht⟩
        · have htm : t.val = m := by omega
          have hseq_eq : seq_s t = (pts idx, y_new) := by simp [seq_s, ht]
          rw [hseq_eq]
          cases t with
          | mk tv htv =>
            dsimp only at htm
            subst tv
            have hpref : (fun i : Fin m => seq_s ⟨i.val, lt_trans i.isLt htv⟩) = seq_m := by
              funext i
              simp [seq_s, i.isLt]
            rw [hpref]
            exact hmis_new
  obtain ⟨seq, b, hx, hy, hmis⟩ := hbuild d le_rfl
  obtain ⟨hstar, hhstarH, hhstar_eq⟩ := hshat b
  refine ⟨seq, ⟨hstar, hhstarH, fun t => ?_⟩, ?_⟩
  · rw [hx t, hy t]
    exact hhstar_eq t
  · unfold onlineMistakeCount
    have hall : Finset.univ.filter (fun t : Fin d =>
        L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
          (seq t).2) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hmis t
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- **Minimax Regret Lower Bound on `Objects.AdvOnlineSetup`:** any shattered set of size `d`
forces `ENNReal.ofReal (d : ℝ) ≤ minimaxRegret (realizableAdvOnlineSetup H) Set.univ d`. -/
theorem adversarial_online_minimaxRegret_ge (H : Finset (X → Y)) {d : ℕ}
    (pts : Fin d → X) (pair : Fin d → Y × Y)
    (hne : ∀ i : Fin d, (pair i).1 ≠ (pair i).2)
    (hshat : ∀ b : Fin d → Bool, ∃ h ∈ H,
      ∀ i : Fin d, h (pts i) = if b i then (pair i).2 else (pair i).1) :
    ENNReal.ofReal (d : ℝ) ≤ minimaxRegret (realizableAdvOnlineSetup H) Set.univ d := by
  unfold minimaxRegret
  refine le_iInf₂ fun L _ => ?_
  obtain ⟨seq, ⟨hstar, hhstarH, hhstar_fit⟩, hmis⟩ :=
    adversarial_online_mistake_lower_bound (H : Set (X → Y)) pts pair hne hshat L
  have hadm : seq ∈ (realizableAdvOnlineSetup H).admissibleSeqs d :=
    ⟨hstar, hhstarH, hhstar_fit⟩
  have hreg : seqRegret (realizableAdvOnlineSetup H) L d seq hstar = (d : ℝ) := by
    unfold seqRegret realizableAdvOnlineSetup
    dsimp only
    simp only [EReal.toReal_coe]
    have hcomp0 : ∑ t : Fin d, (if hstar (seq t).1 = (seq t).2 then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [hhstar_fit t]
    have hcum :
        (∑ t : Fin d,
          if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2 then (0 : ℝ) else 1) = (onlineMistakeCount L seq : ℝ) := by
      unfold onlineMistakeCount
      have hpt : ∀ t : Fin d,
          (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2 then (0 : ℝ) else 1) =
          (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
            (seq t).2 then (1 : ℝ) else 0) := by
        intro t
        by_cases h : L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2 <;> simp [h]
      simp_rw [hpt, Finset.sum_boole]
    rw [hcomp0, sub_zero, hcum, hmis]
  calc ENNReal.ofReal (d : ℝ)
      = ENNReal.ofReal (seqRegret (realizableAdvOnlineSetup H) L d seq hstar) := by rw [hreg]
    _ ≤ worstCaseRegret (realizableAdvOnlineSetup H) L d := by
        unfold worstCaseRegret
        exact le_iSup₂_of_le seq hadm
          (le_iSup₂ (f := fun θ (_ : θ ∈ (realizableAdvOnlineSetup H).comparatorClass) =>
            ENNReal.ofReal (seqRegret (realizableAdvOnlineSetup H) L d seq θ)) hstar hhstarH)

end OnlineAdversarial

/-! ## Section 3: Non-IID Dependent / Block-Independent & `β`-Mixing Sampling -/

section BlockMixingSampling

/-- The `j`-th `τ`-spaced block-subsample index `j * τ < n` for `j : Fin (n / τ)`. -/
def blockSubsampleIdx {n τ : ℕ} (hτ : 1 ≤ τ) (j : Fin (n / τ)) : Fin n :=
  ⟨j.val * τ, by
    have h1 : (j.val + 1) * τ ≤ (n / τ) * τ := Nat.mul_le_mul_right τ j.isLt
    have h2 : (n / τ) * τ ≤ n := Nat.div_mul_le_self n τ
    have h3 : j.val * τ + τ = (j.val + 1) * τ := by ring
    omega⟩

/-- Subsample every `τ`-th coordinate `0, τ, 2τ, ..., ((n / τ) - 1) * τ` of a length-`n` dataset. -/
def blockSubsample {Z : Type*} (n τ : ℕ) (hτ : 1 ≤ τ) (d : Fin n → Z) : Fin (n / τ) → Z :=
  fun j => d (blockSubsampleIdx hτ j)

theorem measurable_blockSubsample {Z : Type*} [MeasurableSpace Z] (n τ : ℕ) (hτ : 1 ≤ τ) :
    Measurable (blockSubsample (Z := Z) n τ hτ) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (blockSubsampleIdx hτ j)

/-- **`τ`-Block-Independent Sampling (`BlockIndependent`):**
a (potentially strongly dependent) dataset law `S` on `Fin n → X × Y` whose `τ`-spaced subsample
`0, τ, ..., ((n / τ) - 1) * τ` is IID with one-example law `ρ`, yielding effective sample size
`n_eff = n / τ`. -/
def BlockIndependent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (ρ : Measure (X × Y)) (τ : ℕ) (hτ : 1 ≤ τ) (S : BatchSampling X Y n) : Prop :=
  S.map (blockSubsample n τ hτ) = StatLean.StatisticalLearning.sampleLaw ρ (n / τ)

/-- **`(τ, β)`-Mixing Sampling (`BetaMixing`):**
a dependent dataset law `S` whose `τ`-spaced subsample is within total variation distance `β` of
the IID product law `sampleLaw ρ (n / τ)`. -/
def BetaMixing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (ρ : Measure (X × Y)) (τ : ℕ) (hτ : 1 ≤ τ) (β : ℝ≥0∞) (S : BatchSampling X Y n) : Prop :=
  Metrics.tvDist (S.map (blockSubsample n τ hτ))
    (StatLean.StatisticalLearning.sampleLaw ρ (n / τ)) ≤ β

/-- Every `BlockIndependent` law satisfies `BetaMixing` with error `β = 0`. -/
theorem BlockIndependent.betaMixing_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n τ : ℕ} {hτ : 1 ≤ τ} {ρ : Measure (X × Y)} {S : BatchSampling X Y n}
    (h : BlockIndependent ρ τ hτ S) : BetaMixing ρ τ hτ 0 S := by
  unfold BetaMixing
  rw [h, Metrics.tvDist_self]

theorem BetaMixing.mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n τ : ℕ} {hτ : 1 ≤ τ} {ρ : Measure (X × Y)} {β₁ β₂ : ℝ≥0∞} {S : BatchSampling X Y n}
    (h : BetaMixing ρ τ hτ β₁ S) (hle : β₁ ≤ β₂) : BetaMixing ρ τ hτ β₂ S :=
  h.trans hle

/-- Every IID law satisfies `BlockIndependent` for every block spacing `τ ≥ 1`. -/
theorem blockIndependent_of_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {S : BatchSampling X Y n}
    (hS : Sampling.IID ρ S) (τ : ℕ) (hτ : 1 ≤ τ) :
    BlockIndependent ρ τ hτ S := by
  unfold BlockIndependent
  rw [hS]
  unfold StatLean.StatisticalLearning.sampleLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  symm
  rw [Measure.map_apply (measurable_blockSubsample n τ hτ) (.univ_pi hs)]
  let T : Finset (Fin n) := Finset.univ.image (blockSubsampleIdx hτ)
  have hinj : Function.Injective (blockSubsampleIdx (n := n) hτ) := by
    intro j₁ j₂ hEq
    have hv : j₁.val * τ = j₂.val * τ := congrArg Fin.val hEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hv)
  let t : Fin n → Set (X × Y) := fun i =>
    if hi : ∃ j : Fin (n / τ), blockSubsampleIdx hτ j = i then s hi.choose else Set.univ
  have hpre : blockSubsample n τ hτ ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext d
    simp only [Set.mem_preimage, Set.mem_univ_pi, blockSubsample]
    constructor
    · intro hd i
      dsimp only [t]
      split_ifs with hi
      · have h := hd hi.choose
        rwa [hi.choose_spec] at h
      · trivial
    · intro hd j
      have h1 := hd (blockSubsampleIdx hτ j)
      have hex : ∃ j' : Fin (n / τ), blockSubsampleIdx hτ j' = blockSubsampleIdx hτ j := ⟨j, rfl⟩
      dsimp only [t] at h1
      simp only [hex, ↓reduceDIte] at h1
      have heq : hex.choose = j := hinj hex.choose_spec
      rwa [heq] at h1
  rw [hpre, Measure.pi_pi]
  have hprod_compl : ∏ i ∈ Tᶜ, ρ (t i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hnot : ¬ ∃ j : Fin (n / τ), blockSubsampleIdx hτ j = i := by
      intro hex
      exact (Finset.mem_compl.mp hi)
        (Finset.mem_image.mpr ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩)
    simp only [t, hnot, ↓reduceDIte, measure_univ]
  rw [← Finset.prod_mul_prod_compl T, hprod_compl, mul_one]
  dsimp only [T]
  rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hex : ∃ j' : Fin (n / τ), blockSubsampleIdx hτ j' = blockSubsampleIdx hτ j := ⟨j, rfl⟩
  dsimp only [t]
  simp only [hex, ↓reduceDIte, hinj hex.choose_spec]

/-- **Exact Reduction to IID at `τ = 1`:**
`BlockIndependent ρ 1 (le_refl 1) S ↔ Sampling.IID ρ S`. -/
theorem blockIndependent_one_iff_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {S : BatchSampling X Y n} :
    BlockIndependent ρ 1 (le_refl 1) S ↔ Sampling.IID ρ S := by
  constructor
  · intro hB
    unfold Sampling.IID StatLean.StatisticalLearning.sampleLaw
    symm
    refine Measure.pi_eq fun s hs => ?_
    symm
    let s' : Fin (n / 1) → Set (X × Y) := fun j => s (blockSubsampleIdx (n := n) (le_refl 1) j)
    have hs' : ∀ j, MeasurableSet (s' j) := fun j => hs _
    have hpre : blockSubsample n 1 (le_refl 1) ⁻¹' Set.univ.pi s' = Set.univ.pi s := by
      ext d
      simp only [Set.mem_preimage, Set.mem_univ_pi, blockSubsample, s']
      constructor
      · intro h i
        have hi : i.val < n / 1 := by simp [Nat.div_one]
        have h1 := h ⟨i.val, hi⟩
        have hidx : blockSubsampleIdx (n := n) (le_refl 1) ⟨i.val, hi⟩ = i := by
          ext; simp [blockSubsampleIdx]
        rwa [hidx] at h1
      · intro h j
        exact h _
    have h1 := congrArg (fun μ : Measure (Fin (n / 1) → X × Y) => μ (Set.univ.pi s')) hB
    rw [Measure.map_apply (measurable_blockSubsample n 1 (le_refl 1)) (.univ_pi hs'), hpre] at h1
    rw [h1]
    unfold StatLean.StatisticalLearning.sampleLaw
    rw [Measure.pi_pi]
    let e : Fin (n / 1) ≃ Fin n :=
      { toFun := blockSubsampleIdx (n := n) (le_refl 1)
        invFun := fun i => ⟨i.val, by simp [Nat.div_one]⟩
        left_inv := fun j => by ext; simp [blockSubsampleIdx]
        right_inv := fun i => by ext; simp [blockSubsampleIdx] }
    exact (Equiv.prod_comp e (fun i => ρ (s i))).symm
  · intro hS
    exact blockIndependent_of_iid hS 1 (le_refl 1)

/-- **`(τ - 1)`-Dependence Implies `BlockIndependent`:** any probability dataset law `S`
satisfying `Assumptions.World.Sampling.MDependent (τ - 1) S` whose `τ`-spaced marginals equal `ρ`
automatically satisfies `BlockIndependent ρ τ hτ S`. -/
theorem mDependent_blockIndependent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n τ : ℕ} (hτ : 1 ≤ τ) {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : BatchSampling X Y n} [IsProbabilityMeasure S]
    (hdep : Sampling.MDependent (τ - 1) S)
    (hmarg : ∀ j : Fin (n / τ), S.map (fun d => d (blockSubsampleIdx hτ j)) = ρ) :
    BlockIndependent ρ τ hτ S := by
  unfold BlockIndependent StatLean.StatisticalLearning.sampleLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  symm
  rw [Measure.map_apply (measurable_blockSubsample n τ hτ) (.univ_pi hs)]
  have hind : ∀ r : ℕ, (hr : r ≤ n / τ) →
      S {d : Fin n → X × Y | ∀ j : Fin (n / τ), j.val < r → d (blockSubsampleIdx hτ j) ∈ s j} =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (n / τ) => j.val < r), ρ (s j) := by
    intro r
    induction r with
    | zero =>
      intro _
      have huniv : {d : Fin n → X × Y |
          ∀ j : Fin (n / τ), j.val < 0 → d (blockSubsampleIdx hτ j) ∈ s j} = Set.univ := by
        ext d; simp
      have hempty : Finset.univ.filter (fun j : Fin (n / τ) => j.val < 0) = ∅ := by
        ext j; simp
      rw [huniv, hempty, measure_univ, Finset.prod_empty]
    | succ m ih =>
      intro hm1
      let j₀ : Fin (n / τ) := ⟨m, hm1⟩
      let A : Set (Fin n → X × Y) :=
        {d | ∀ j : Fin (n / τ), j.val < m → d (blockSubsampleIdx hτ j) ∈ s j}
      let B : Set (Fin n → X × Y) := {d | d (blockSubsampleIdx hτ j₀) ∈ s j₀}
      have hAB : {d : Fin n → X × Y |
          ∀ j : Fin (n / τ), j.val < m + 1 → d (blockSubsampleIdx hτ j) ∈ s j} = A ∩ B := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B]
        constructor
        · intro h
          exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h j₀ (Nat.lt_succ_self m)⟩
        · rintro ⟨hA, hB⟩ j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · exact hA j hlt
          · have hj0 : j = j₀ := Fin.ext heq
            rwa [hj0]
      have hSB : S B = ρ (s j₀) := by
        have hmeas : Measurable (fun d : Fin n → X × Y => d (blockSubsampleIdx hτ j₀)) :=
          measurable_pi_apply _
        have h1 := congrArg (fun μ : Measure (X × Y) => μ (s j₀)) (hmarg j₀)
        rwa [Measure.map_apply hmeas (hs j₀)] at h1
      have hfilt : Finset.univ.filter (fun j : Fin (n / τ) => j.val < m + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin (n / τ) => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j₀]
        omega
      have hj0_not : j₀ ∉ Finset.univ.filter (fun j : Fin (n / τ) => j.val < m) := by
        simp [j₀]
      rw [hAB, hfilt, Finset.prod_insert hj0_not]
      by_cases hm0 : m = 0
      · subst hm0
        have hAu : A = Set.univ := by ext d; simp [A]
        have hfe : Finset.univ.filter (fun j : Fin (n / τ) => j.val < 0) = ∅ := by ext j; simp
        rw [hAu, Set.univ_inter, hSB, hfe, Finset.prod_empty, mul_one]
      · let k : ℕ := (m - 1) * τ
        let U : Set ({i : Fin n // i.val ≤ k} → X × Y) :=
          {g | ∀ j : Fin (n / τ), (hj : j.val < m) →
            g ⟨blockSubsampleIdx hτ j, by
              change j.val * τ ≤ (m - 1) * τ
              exact Nat.mul_le_mul_right τ (by omega)⟩ ∈ s j}
        let V : Set ({i : Fin n // k + (τ - 1) < i.val} → X × Y) :=
          {g | g ⟨blockSubsampleIdx hτ j₀, by
            change (m - 1) * τ + (τ - 1) < m * τ
            have hmul : (m - 1) * τ + τ = m * τ := by
              have h1 : (m - 1) + 1 = m := by omega
              calc (m - 1) * τ + τ = ((m - 1) + 1) * τ := by ring
                _ = m * τ := by rw [h1]
            omega⟩ ∈ s j₀}
        have hU_meas : MeasurableSet U := by
          have hEq : U = ⋂ j : {j : Fin (n / τ) // j.val < m},
              (fun g : {i : Fin n // i.val ≤ k} → X × Y =>
                g ⟨blockSubsampleIdx hτ j.1, by
                  change j.1.val * τ ≤ (m - 1) * τ
                  exact Nat.mul_le_mul_right τ (by omega)⟩) ⁻¹' s j.1 := by
            ext g; simp [U]
          rw [hEq]
          exact MeasurableSet.iInter fun j => measurable_pi_apply _ (hs j.1)
        have hV_meas : MeasurableSet V := measurable_pi_apply _ (hs j₀)
        have hA_pre : A = (fun d (i : {i : Fin n // i.val ≤ k}) => d i) ⁻¹' U := by
          ext d; simp [A, U]
        have hB_pre : B = (fun d (i : {i : Fin n // k + (τ - 1) < i.val}) => d i) ⁻¹' V := by
          ext d; simp [B, V]
        have hmul_prob : S (A ∩ B) = S A * S B := by
          rw [hA_pre, hB_pre]
          exact (hdep k).measure_inter_preimage_eq_mul U V hU_meas hV_meas
        rw [hmul_prob, ih (Nat.le_of_succ_le hm1), hSB, mul_comm]
  have hfull := hind (n / τ) le_rfl
  have hset : blockSubsample n τ hτ ⁻¹' Set.univ.pi s =
      {d : Fin n → X × Y |
        ∀ j : Fin (n / τ), j.val < n / τ → d (blockSubsampleIdx hτ j) ∈ s j} := by
    ext d
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, blockSubsample]
    exact ⟨fun h j _ => h j, fun h j => h j j.isLt⟩
  have hfilt : Finset.univ.filter (fun j : Fin (n / τ) => j.val < n / τ) = Finset.univ := by
    ext j; simp
  rw [hset, hfull, hfilt]

/-- Expand `⌈n / τ⌉` independent block draws into a length-`n` dependent dataset by repeating each
block draw for `τ` consecutive steps. -/
def blockExpand {Z : Type*} (n τ : ℕ) (hτ : 1 ≤ τ)
    (b : Fin ((n + τ - 1) / τ) → Z) : Fin n → Z :=
  fun i => b ⟨i.val / τ, by
    have h1 : (i.val / τ + 1) * τ ≤ n + τ - 1 := by
      have h2 : (i.val / τ) * τ ≤ i.val := Nat.div_mul_le_self i.val τ
      have h3 : i.val + 1 ≤ n := i.isLt
      have h4 : (i.val / τ + 1) * τ = (i.val / τ) * τ + τ := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1⟩

/-- Explicit strictly non-IID `τ`-block-correlated dataset law repeating `⌈n / τ⌉` independent
draws from `ρ` across blocks of length `τ`. -/
def blockCorrelatedLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (n τ : ℕ) (hτ : 1 ≤ τ) : BatchSampling X Y n :=
  (StatLean.StatisticalLearning.sampleLaw ρ ((n + τ - 1) / τ)).map (blockExpand n τ hτ)

/-- `blockCorrelatedLaw` satisfies `BlockIndependent ρ τ hτ` for every `n, τ ≥ 1`. -/
theorem blockCorrelatedLaw_blockIndependent {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (n τ : ℕ) (hτ : 1 ≤ τ) :
    BlockIndependent ρ τ hτ (blockCorrelatedLaw ρ n τ hτ) := by
  unfold BlockIndependent blockCorrelatedLaw
  have hexp_meas : Measurable (blockExpand (Z := X × Y) n τ hτ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [Measure.map_map (measurable_blockSubsample n τ hτ) hexp_meas]
  unfold StatLean.StatisticalLearning.sampleLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  symm
  rw [Measure.map_apply ((measurable_blockSubsample n τ hτ).comp hexp_meas) (.univ_pi hs)]
  let k : ℕ := (n + τ - 1) / τ
  have hmk : n / τ ≤ k := Nat.div_le_div_right (by omega)
  let t : Fin k → Set (X × Y) := fun j => if hj : j.val < n / τ then s ⟨j.val, hj⟩ else Set.univ
  have hpre : (blockSubsample n τ hτ ∘ blockExpand n τ hτ) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext b
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, blockSubsample, blockExpand]
    constructor
    · intro hb j
      dsimp only [t]
      split_ifs with hj
      · have h1 := hb ⟨j.val, hj⟩
        have hdiv : (blockSubsampleIdx hτ ⟨j.val, hj⟩).val / τ = j.val := by
          change (j.val * τ) / τ = j.val
          exact Nat.mul_div_cancel j.val (by omega)
        convert h1 using 2
        exact Fin.ext hdiv.symm
      · trivial
    · intro hb j
      have hj : j.val < k := lt_of_lt_of_le j.isLt hmk
      have h1 := hb ⟨j.val, hj⟩
      dsimp only [t] at h1
      simp only [j.isLt, ↓reduceDIte] at h1
      have hdiv : (blockSubsampleIdx hτ j).val / τ = j.val := by
        change (j.val * τ) / τ = j.val
        exact Nat.mul_div_cancel j.val (by omega)
      convert h1 using 2
      exact Fin.ext hdiv
  rw [hpre, Measure.pi_pi]
  let S_lt : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.val < n / τ)
  have hcompl : ∏ j ∈ S_ltᶜ, ρ (t j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hnot : ¬ (j.val < n / τ) := by
      intro hlt
      exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    simp only [t, hnot, ↓reduceDIte, measure_univ]
  rw [← Finset.prod_mul_prod_compl S_lt, hcompl, mul_one]
  refine Finset.prod_bij (fun (i : Fin (n / τ)) _ => (⟨i.val, lt_of_lt_of_le i.isLt hmk⟩ : Fin k))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
    (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by simp only [t, i.isLt, ↓reduceDIte])

/-- **Strict Non-IID Separation:** for any block size `τ ≥ 2`, sample size `n ≥ 2`, and
non-degenerate event `0 < ρ A < 1`, `blockCorrelatedLaw ρ n τ hτ` is NOT `Sampling.IID ρ`. -/
theorem blockCorrelatedLaw_not_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {n τ : ℕ} (hn : 2 ≤ n) (hτ : 2 ≤ τ)
    {A : Set (X × Y)} (hA : MeasurableSet A) (hApos : 0 < ρ A) (hAlt : ρ A < 1) :
    ¬ Sampling.IID ρ (blockCorrelatedLaw ρ n τ (by omega)) := by
  intro hiid
  let E : Set (Fin n → X × Y) :=
    {d | d ⟨0, by omega⟩ ∈ A ∧ d ⟨1, by omega⟩ ∈ Aᶜ}
  have hmeas0 : Measurable (fun d : Fin n → X × Y => d ⟨0, by omega⟩) := measurable_pi_apply _
  have hmeas1 : Measurable (fun d : Fin n → X × Y => d ⟨1, by omega⟩) := measurable_pi_apply _
  have hE : MeasurableSet E := (hmeas0 hA).inter (hmeas1 hA.compl)
  have hzero : blockCorrelatedLaw ρ n τ (by omega) E = 0 := by
    unfold blockCorrelatedLaw
    have hexp_meas : Measurable (blockExpand (Z := X × Y) n τ (by omega)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    rw [Measure.map_apply hexp_meas hE]
    have hempty : blockExpand (Z := X × Y) n τ (by omega) ⁻¹' E = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, E, Set.mem_ofPred_eq,
        blockExpand]
      rintro ⟨h0, h1⟩
      have hdiv0 : (0 : ℕ) / τ = 0 := Nat.zero_div τ
      have hdiv1 : (1 : ℕ) / τ = 0 := Nat.div_eq_of_lt (by omega)
      refine h1 ?_
      convert h0 using 2
      exact Fin.ext (hdiv1.trans hdiv0.symm)
    rw [hempty, measure_empty]
  have hpos : 0 < StatLean.StatisticalLearning.sampleLaw ρ n E := by
    let t : Fin n → Set (X × Y) := fun i =>
      if i.val = 0 then A else if i.val = 1 then Aᶜ else Set.univ
    have hEpi : E = Set.univ.pi t := by
      ext d
      simp only [E, Set.mem_ofPred_eq, Set.mem_univ_pi, t]
      constructor
      · rintro ⟨h0, h1⟩ i
        split_ifs with hi0 hi1
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rwa [hi]
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rwa [hi]
        · trivial
      · intro h
        exact ⟨by simpa using h ⟨0, by omega⟩, by simpa using h ⟨1, by omega⟩⟩
    unfold StatLean.StatisticalLearning.sampleLaw
    rw [hEpi, Measure.pi_pi]
    have hprod_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < ρ (t i) := by
      intro i _
      dsimp only [t]
      split_ifs
      · exact hApos
      · rw [measure_compl hA (measure_ne_top ρ A), measure_univ]
        exact tsub_pos_of_lt hAlt
      · rw [measure_univ]; exact zero_lt_one
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => (hprod_pos i hi).ne')
  rw [hiid] at hzero
  exact hpos.ne' hzero

/-- Single-hypothesis survival probability under an `m`-sample IID product law on finite `X`. -/
theorem finite_iid_zero_empRisk_le_exp {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : Measure X} [IsProbabilityMeasure P_X]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar) (m : ℕ) (h : X → Y) :
    StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) m
        {d | ∀ j : Fin m, h (d j).1 = (d j).2} ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ) * (P_X {x | h x ≠ fstar x}).toReal)) := by
  let ρ : Measure (X × Y) := P_X ⊗ₘ κ
  have hprob_ρ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hρ_eq : ρ = P_X.map (fun x => (x, fstar x)) := by
    unfold ρ
    have hκ : κ = Kernel.deterministic fstar (measurable_of_countable _) := by
      ext x s _
      rw [hf x, Kernel.deterministic_apply]
    rw [hκ]
    exact Measure.compProd_deterministic (measurable_of_countable _)
  have hmeas_eq : MeasurableSet {z : X × Y | h z.1 = z.2} := by
    have heq : {z : X × Y | h z.1 = z.2} = ⋃ x : X, ({x} : Set X) ×ˢ ({h x} : Set Y) := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun he => ⟨x, rfl, he.symm⟩, fun ⟨x', hx, hy⟩ => by rw [hx, hy]⟩
    rw [heq]
    exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (measurableSet_singleton (h x))
  have hle1 : (P_X {x | h x ≠ fstar x}).toReal ≤ 1 := by
    have hm1 : P_X {x | h x ≠ fstar x} ≤ 1 :=
      (measure_mono (Set.subset_univ {x : X | h x ≠ fstar x})).trans_eq (measure_univ (μ := P_X))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm1
  have h1 : ρ {z : X × Y | h z.1 = z.2} =
      ENNReal.ofReal (1 - (P_X {x | h x ≠ fstar x}).toReal) := by
    rw [hρ_eq, Measure.map_apply (measurable_of_countable _) hmeas_eq]
    have hpre : (fun x : X => (x, fstar x)) ⁻¹' {z : X × Y | h z.1 = z.2} =
        {x : X | h x ≠ fstar x}ᶜ := by
      ext x; simp
    rw [hpre, measure_compl (Set.toFinite _).measurableSet (measure_ne_top P_X _),
      measure_univ (μ := P_X),
      ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top P_X {x | h x ≠ fstar x})]
  have hpi : {d : Fin m → X × Y | ∀ j : Fin m, h (d j).1 = (d j).2} =
      Set.univ.pi (fun _ : Fin m => {z : X × Y | h z.1 = z.2}) := by
    ext d; simp
  unfold StatLean.StatisticalLearning.sampleLaw
  change Measure.pi (fun _ : Fin m => ρ) {d | ∀ j : Fin m, h (d j).1 = (d j).2} ≤ _
  rw [hpi, Measure.pi_pi]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hle1)]
  exact ENNReal.ofReal_le_ofReal (pow_one_sub_le_exp hle1 m)

/-- **Block-Independent Finite-Class Generalization Bound:**
for a `τ`-block-independent dependent dataset law `S` of length `n` (`BlockIndependent (P_X ⊗ₘ κ) τ hτ S`),
`Pr_S[∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < (P_X {x | h x ≠ fstar x}).toReal] ≤ |H| * exp (-(n / τ) * ε)`. -/
theorem blockMixing_finite_class_zero_empRisk_bound {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : Measure X} [IsProbabilityMeasure P_X]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar)
    {n τ : ℕ} (hτ : 1 ≤ τ) {S : BatchSampling X Y n}
    (hS : BlockIndependent (P_X ⊗ₘ κ) τ hτ S)
    (H : Finset (X → Y)) (ε : ℝ) :
    S {d | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
        ε < (P_X {x | h x ≠ fstar x}).toReal} ≤
      ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  let Hbad : Finset (X → Y) := H.filter (fun h => ε < (P_X {x | h x ≠ fstar x}).toReal)
  let Esub : Set (Fin (n / τ) → X × Y) :=
    ⋃ h ∈ Hbad, {d' : Fin (n / τ) → X × Y | ∀ j : Fin (n / τ), h (d' j).1 = (d' j).2}
  have hEsub_meas : MeasurableSet Esub :=
    MeasurableSet.biUnion (Finset.countable_toSet Hbad) fun h _ => measurableSet_zero_empRisk h
  have hsub :
      {d : Fin n → X × Y | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
          ε < (P_X {x | h x ≠ fstar x}).toReal} ⊆
        blockSubsample n τ hτ ⁻¹' Esub := by
    rintro d ⟨h, hhH, hfit, hbad⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hbad⟩)
      (fun j => hfit (blockSubsampleIdx hτ j))
  calc S {d | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
            ε < (P_X {x | h x ≠ fstar x}).toReal}
      ≤ S (blockSubsample n τ hτ ⁻¹' Esub) := measure_mono hsub
    _ = (S.map (blockSubsample n τ hτ)) Esub :=
        (Measure.map_apply (measurable_blockSubsample n τ hτ) hEsub_meas).symm
    _ = StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ) Esub := by rw [hS]
    _ ≤ ∑ h ∈ Hbad, StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ)
          {d' | ∀ j : Fin (n / τ), h (d' j).1 = (d' j).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ Hbad, ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hbad : ε < (P_X {x | h x ≠ fstar x}).toReal := (Finset.mem_filter.mp hh).2
        refine (finite_iid_zero_empRisk_le_exp hf (n / τ) h).trans ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) (n / τ)]
    _ = (Hbad.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
    _ = ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem measure_le_add_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    μ s ≤ ν s + Metrics.tvDist μ ν := by
  have habs := abs_measure_real_sub_le_tvDist_toReal μ ν hs
  have hreal : (μ s).toReal ≤ (ν s).toReal + (Metrics.tvDist μ ν).toReal := by
    have h1 := (abs_le.mp habs).2
    linarith
  have h1 := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal (measure_ne_top μ s),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top ν s),
    ENNReal.ofReal_toReal (Metrics.tvDist_ne_top μ ν)] at h1
  exact h1

/-- **Approximate `β`-Mixing Extension (Markov Chains with Total-Variation Mixing Error `β`):**
if `BetaMixing (P_X ⊗ₘ κ) τ hτ β S`, then the failure probability is at most
`|H| * exp (-(n / τ) * ε) + β`. -/
theorem betaMixing_finite_class_zero_empRisk_bound {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : Measure X} [IsProbabilityMeasure P_X]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar)
    {n τ : ℕ} (hτ : 1 ≤ τ) {S : BatchSampling X Y n} [IsFiniteMeasure S]
    {β : ℝ≥0∞}
    (hmix : BetaMixing (P_X ⊗ₘ κ) τ hτ β S)
    (H : Finset (X → Y)) (ε : ℝ) :
    S {d | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
        ε < (P_X {x | h x ≠ fstar x}).toReal} ≤
      ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β := by
  let Hbad : Finset (X → Y) := H.filter (fun h => ε < (P_X {x | h x ≠ fstar x}).toReal)
  let Esub : Set (Fin (n / τ) → X × Y) :=
    ⋃ h ∈ Hbad, {d' : Fin (n / τ) → X × Y | ∀ j : Fin (n / τ), h (d' j).1 = (d' j).2}
  have hEsub_meas : MeasurableSet Esub :=
    MeasurableSet.biUnion (Finset.countable_toSet Hbad) fun h _ => measurableSet_zero_empRisk h
  have hsub :
      {d : Fin n → X × Y | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
          ε < (P_X {x | h x ≠ fstar x}).toReal} ⊆
        blockSubsample n τ hτ ⁻¹' Esub := by
    rintro d ⟨h, hhH, hfit, hbad⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hhH, hbad⟩)
      (fun j => hfit (blockSubsampleIdx hτ j))
  have _ : IsProbabilityMeasure (P_X ⊗ₘ κ) := inferInstance
  have _ : IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ)) := by
    unfold StatLean.StatisticalLearning.sampleLaw; infer_instance
  have _ : IsFiniteMeasure (S.map (blockSubsample n τ hτ)) :=
    Measure.isFiniteMeasure_map S (blockSubsample n τ hτ)
  have hiid_le : StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ) Esub ≤
      ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
    calc StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ) Esub
        ≤ ∑ h ∈ Hbad, StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ)
            {d' | ∀ j : Fin (n / τ), h (d' j).1 = (d' j).2} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _h ∈ Hbad, ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hbad : ε < (P_X {x | h x ≠ fstar x}).toReal := (Finset.mem_filter.mp hh).2
          refine (finite_iid_zero_empRisk_le_exp hf (n / τ) h).trans ?_
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          nlinarith [Nat.cast_nonneg (α := ℝ) (n / τ)]
      _ = (Hbad.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) * ε)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le H _)) zero_le
      _ = ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc S {d | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
            ε < (P_X {x | h x ≠ fstar x}).toReal}
      ≤ S (blockSubsample n τ hτ ⁻¹' Esub) := measure_mono hsub
    _ = (S.map (blockSubsample n τ hτ)) Esub :=
        (Measure.map_apply (measurable_blockSubsample n τ hτ) hEsub_meas).symm
    _ ≤ StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ) Esub +
          Metrics.tvDist (S.map (blockSubsample n τ hτ))
            (StatLean.StatisticalLearning.sampleLaw (P_X ⊗ₘ κ) (n / τ)) :=
        measure_le_add_tvDist _ _ hEsub_meas
    _ ≤ ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β :=
        add_le_add hiid_le hmix

/-- **`Objects.BatchSetup`-Grounded `β`-Mixing Finite-Class Generalization Bound:**
holds for ANY finite-domain probability population `s.world.population` (not restricted to
uniform!), deterministic task, `0-1` loss, and `BetaMixing` dependent sampling law. -/
theorem betaMixing_setup_finite_class_bound {X Y Θ U : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq Y]
    [Fintype Θ] [MeasurableSpace U]
    {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ)
    (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population]
    [IsFiniteMeasure s.sampling]
    {fstar : X → Y} (hf : Task.Deterministic s.world.task fstar)
    (hloss : Objective.ZeroOne s.loss)
    {β : ℝ≥0∞} (hmix : BetaMixing (dataLaw s) τ hτ β s.sampling)
    (ε : ℝ) :
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β := by
  have : IsMarkovKernel s.world.task := hf.isMarkovKernel
  let H : Finset (X → Y) := Finset.univ.image s.model
  have hcardH : (H.card : ℝ) ≤ (Fintype.card Θ : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := s.model) (s := Finset.univ)).trans_eq
      Finset.card_univ
  have hrisk_eq : ∀ θ : Θ, realRisk s θ = (s.world.population {x | s.model θ x ≠ fstar x}).toReal := by
    intro θ
    have hpoint : pointLossReal s θ =
        fun z : X × Y => if s.model θ z.1 = z.2 then (0 : ℝ) else 1 := by
      funext z
      unfold Objective.ZeroOne at hloss
      simp [pointLossReal, pointLoss, hloss]
    unfold realRisk StatLean.StatisticalLearning.risk dataLaw
    rw [hpoint, Task.Deterministic.zeroOne_realRisk_eq_taskDist s.world hf (measurable_zeroOne_pair _)]
    rfl
  have hsub :
      {d : Fin n → X × Y | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ⊆
        {d : Fin n → X × Y | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
          ε < (s.world.population {x | h x ≠ fstar x}).toReal} := by
    rintro d ⟨θ, hemp, hrisk⟩
    refine ⟨s.model θ, Finset.mem_image_of_mem _ (Finset.mem_univ θ), ?_, ?_⟩
    · exact (realEmpRisk_eq_zero_iff_forall_eq hn1 s hloss d θ).mp hemp
    · rwa [hrisk_eq θ] at hrisk
  calc s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ}
      ≤ s.sampling {d | ∃ h ∈ H, (∀ i : Fin n, h (d i).1 = (d i).2) ∧
          ε < (s.world.population {x | h x ≠ fstar x}).toReal} := measure_mono hsub
    _ ≤ ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β :=
        betaMixing_finite_class_zero_empRisk_bound hf hτ hmix H ε
    _ ≤ ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β :=
        add_le_add
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcardH (Real.exp_nonneg _)))
          le_rfl

/-- **`Objects.BatchSetup`-Grounded `BlockIndependent` Finite-Class Generalization Bound:**
exact `β = 0` specialization of `betaMixing_setup_finite_class_bound`. -/
theorem blockMixing_setup_finite_class_bound {X Y Θ U : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq Y]
    [Fintype Θ] [MeasurableSpace U]
    {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ)
    (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population]
    [IsFiniteMeasure s.sampling]
    {fstar : X → Y} (hf : Task.Deterministic s.world.task fstar)
    (hloss : Objective.ZeroOne s.loss)
    (hB : BlockIndependent (dataLaw s) τ hτ s.sampling)
    (ε : ℝ) :
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  simpa using betaMixing_setup_finite_class_bound hn1 hτ s hf hloss hB.betaMixing_zero ε

end BlockMixingSampling

/-! ## Section 4: Layer 4 `TheoremFamily` & Kernel-Checked Dominance Hierarchy -/

section Families

section MixingFamilies

variable (X Y Θ U : Type*) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq Y]
  [Fintype Θ] [MeasurableSpace U]

/-- Region of finite-domain deterministic `0-1` batch setups with `(τ, β)`-mixing sampling. -/
def BetaMixingRegion {n τ : ℕ} (hτ : 1 ≤ τ) (β : ℝ≥0∞) : BatchRegion X Y Y Θ U n :=
  {s | IsProbabilityMeasure s.world.population ∧
       IsFiniteMeasure s.sampling ∧
       (∃ fstar : X → Y, Task.Deterministic s.world.task fstar) ∧
       Objective.ZeroOne s.loss ∧
       BetaMixing (dataLaw s) τ hτ β s.sampling}

/-- Region of finite-domain deterministic `0-1` batch setups with `τ`-block-independent sampling. -/
def BlockIndependentRegion {n τ : ℕ} (hτ : 1 ≤ τ) : BatchRegion X Y Y Θ U n :=
  {s | IsProbabilityMeasure s.world.population ∧
       IsFiniteMeasure s.sampling ∧
       (∃ fstar : X → Y, Task.Deterministic s.world.task fstar) ∧
       Objective.ZeroOne s.loss ∧
       BlockIndependent (dataLaw s) τ hτ s.sampling}

/-- Region of finite-domain deterministic `0-1` batch setups with `(τ - 1)`-dependent sampling
and stationary `τ`-spaced marginals equal to `dataLaw s`. -/
def MDependentRegion {n τ : ℕ} (hτ : 1 ≤ τ) : BatchRegion X Y Y Θ U n :=
  {s | IsProbabilityMeasure s.world.population ∧
       IsProbabilityMeasure s.sampling ∧
       (∃ fstar : X → Y, Task.Deterministic s.world.task fstar) ∧
       Objective.ZeroOne s.loss ∧
       Sampling.MDependent (τ - 1) s.sampling ∧
       ∀ j : Fin (n / τ), s.sampling.map (fun d => d (blockSubsampleIdx hτ j)) = dataLaw s}

/-- Region of finite-domain deterministic `0-1` batch setups with IID sampling. -/
def IIDFiniteClassRegion (n : ℕ) : BatchRegion X Y Y Θ U n :=
  {s | IsProbabilityMeasure s.world.population ∧
       (∃ fstar : X → Y, Task.Deterministic s.world.task fstar) ∧
       Objective.ZeroOne s.loss ∧
       Sampling.IID (dataLaw s) s.sampling}

/-- **`β`-Mixing Finite-Class Generalization `TheoremFamily`** on `Objects.BatchSetup`. -/
def betaMixingSetupFamily {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ) (β : ℝ≥0∞) (ε : ℝ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := BetaMixingRegion X Y Θ U hτ β
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hprobP, hfinS, ⟨fstar, hf⟩, hloss, hmix⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsFiniteMeasure s.sampling := hfinS
    exact betaMixing_setup_finite_class_bound hn1 hτ s hf hloss hmix ε

/-- **`τ`-Block-Independent Finite-Class Generalization `TheoremFamily`** on `Objects.BatchSetup`. -/
def blockIndependentSetupFamily {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ) (ε : ℝ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := BlockIndependentRegion X Y Θ U hτ
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := by
    rintro s ⟨hprobP, hfinS, ⟨fstar, hf⟩, hloss, hB⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsFiniteMeasure s.sampling := hfinS
    exact blockMixing_setup_finite_class_bound hn1 hτ s hf hloss hB ε

/-- **`(τ - 1)`-Dependent Finite-Class Generalization `ClaimSpec`** (subsumed by
`blockIndependentSetupFamily`). -/
def mDependentSetupSpec {n τ : ℕ} (hτ : 1 ≤ τ) (ε : ℝ) :
    ClaimSpec (BatchSetup X Y Y Θ U n) where
  region := MDependentRegion X Y Θ U hτ
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }

/-- **IID Finite-Class Generalization `ClaimSpec`** (subsumed by `blockIndependentSetupFamily`
at `τ = 1`). -/
def iidSetupFiniteClassSpec (n : ℕ) (ε : ℝ) : ClaimSpec (BatchSetup X Y Y Θ U n) where
  region := IIDFiniteClassRegion X Y Θ U n
  conclusion := fun s =>
    s.sampling {d | ∃ θ : Θ, realEmpRisk s d θ = 0 ∧ ε < realRisk s θ} ≤
      ENNReal.ofReal ((Fintype.card Θ : ℝ) * Real.exp (-(n : ℝ) * ε))
  family := .generalization
  signature :=
    { observable := .generalization
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }

/-- **Kernel-checked dominance (`BetaMixing (β = 0) ⪰ BlockIndependent`)**. -/
theorem betaMixing_dominates_blockIndependent {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ) (ε : ℝ) :
    Dominates
      (betaMixingSetupFamily X Y Θ U hn1 hτ 0 ε).toClaimSpec
      (blockIndependentSetupFamily X Y Θ U hn1 hτ ε).toClaimSpec := by
  refine ⟨?_, fun s _ h => ?_⟩
  · rintro s ⟨hprobP, hfinS, hf, hloss, hB⟩
    exact ⟨hprobP, hfinS, hf, hloss, hB.betaMixing_zero⟩
  · simpa [betaMixingSetupFamily, blockIndependentSetupFamily] using h

/-- **Kernel-checked dominance (`BlockIndependent ⪰ MDependent (τ - 1)`)**. -/
theorem blockIndependent_dominates_mDependent {n τ : ℕ} (hn1 : 1 ≤ n) (hτ : 1 ≤ τ) (ε : ℝ) :
    Dominates
      (blockIndependentSetupFamily X Y Θ U hn1 hτ ε).toClaimSpec
      (mDependentSetupSpec X Y Θ U hτ ε) := by
  refine ⟨?_, fun _ _ h => h⟩
  rintro s ⟨hprobP, hprobS, ⟨fstar, hf⟩, hloss, hdep, hmarg⟩
  have : IsProbabilityMeasure s.world.population := hprobP
  have : IsMarkovKernel s.world.task := hf.isMarkovKernel
  have : IsProbabilityMeasure (dataLaw s) := by unfold dataLaw World.dataLaw; infer_instance
  have : IsProbabilityMeasure s.sampling := hprobS
  exact ⟨hprobP, inferInstance, ⟨fstar, hf⟩, hloss, mDependent_blockIndependent hτ hdep hmarg⟩

/-- **Kernel-checked dominance (`BlockIndependent (τ = 1) ⪰ IID`)**. -/
theorem blockIndependent_dominates_iid {n : ℕ} (hn1 : 1 ≤ n) (ε : ℝ) :
    Dominates
      (blockIndependentSetupFamily X Y Θ U hn1 (le_refl 1) ε).toClaimSpec
      (iidSetupFiniteClassSpec X Y Θ U n ε) := by
  refine ⟨?_, fun s _ h => ?_⟩
  · rintro s ⟨hprobP, ⟨fstar, hf⟩, hloss, hiid⟩
    have : IsProbabilityMeasure s.world.population := hprobP
    have : IsMarkovKernel s.world.task := hf.isMarkovKernel
    have : IsProbabilityMeasure (dataLaw s) := by unfold dataLaw World.dataLaw; infer_instance
    have hprobS : IsProbabilityMeasure s.sampling := by
      rw [hiid]
      unfold StatLean.StatisticalLearning.sampleLaw
      infer_instance
    exact ⟨hprobP, inferInstance, ⟨fstar, hf⟩, hloss, blockIndependent_of_iid hiid 1 (le_refl 1)⟩
  · simpa [blockIndependentSetupFamily, iidSetupFiniteClassSpec, Nat.div_one] using h

end MixingFamilies

/-- **Adversarial Online Halving Regret Upper-Bound `TheoremFamily`** on `Objects.AdvOnlineSetup`. -/
def halvingAdvOnlineRegretFamily {X Y : Type*} (H : Finset (X → Y)) (hH : H.Nonempty) (T : ℕ) :
    TheoremFamily (AdvOnlineSetup X Y Y (X → Y)) where
  region := {s | s = realizableAdvOnlineSetup H}
  conclusion := fun s =>
    worstCaseRegret s (halvingLearner H hH) T ≤ ENNReal.ofReal (Nat.log 2 H.card : ℝ)
  family := .generalization
  signature :=
    { observable := .regret
      operator := .valueBound
      quantifier := .deterministic
      modality := .upper }
  proved := by
    rintro s rfl
    exact halving_advOnline_worstCaseRegret_le H hH T

/-- **Adversarial Online Minimax Regret Lower-Bound `TheoremFamily`** on `Objects.AdvOnlineSetup`. -/
def adversarialMinimaxRegretLowerFamily {X Y : Type*} (H : Finset (X → Y)) (d : ℕ) :
    TheoremFamily (AdvOnlineSetup X Y Y (X → Y)) where
  region := {s | s = realizableAdvOnlineSetup H ∧
    ∃ (pts : Fin d → X) (pair : Fin d → Y × Y),
      (∀ i : Fin d, (pair i).1 ≠ (pair i).2) ∧
      (∀ b : Fin d → Bool, ∃ h ∈ H,
        ∀ i : Fin d, h (pts i) = if b i then (pair i).2 else (pair i).1)}
  conclusion := fun s =>
    ENNReal.ofReal (d : ℝ) ≤ minimaxRegret s Set.univ d
  family := .limits
  signature :=
    { observable := .regret
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := by
    rintro s ⟨rfl, pts, pair, hne, hshat⟩
    exact adversarial_online_minimaxRegret_ge H pts pair hne hshat

end Families

end OpenTheory.Theorems.Generalization.ExpandedAssumptions
