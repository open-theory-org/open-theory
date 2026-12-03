import Assumptions.Generative.Contexts
import Assumptions.Instances.FoldedModularAddition
import Assumptions.Instances.RelabelledModularAddition
import Foundations.Probability.TotalVariation
import Theory.Generative.FiniteWithoutReplacement
import Theory.Generative.FoldedModAdd
import Theory.Generative.ModArithArchitectures
import Theory.Generative.RelabelledModAdd
import Theory.Generative.RelabelledModAddSampling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-! # Expanded Assumption Families Theory (`G5`)

Formalizes five theorem-driven expanded assumption families across OpenTheory's sibling L3 contexts
(`StreamContext`, `AdvOnlineContext`, `ScaleContext`, `AdaptContext`) and non-IID sampling axes:

1. **General Finite Abelian Groups `G` (Unifying `ZMod p`, `ZMod p₁ × ZMod p₂`, & XOR `(ZMod 2)^d`):**
   * `relabelGroupTarget`, `relabelGroupTask`, `groupHypothesisClass`, `groupTargetStabilizer`.
   * Exact stabilizer isomorphism
     `group_stabilizer_equiv_addAut : groupTargetStabilizer G ≃* Multiplicative (AddAut G)`
     and equivalence `group_relabelTarget_eq_iff`.
   * Exact Orbit–Stabilizer identity `card_groupHypothesisClass`:
     `Nat.card (groupHypothesisClass G) * Fintype.card (AddAut G) = (Fintype.card G).factorial`.
   * Non-identifiability of `π` whenever `2 ≤ Fintype.card (AddAut G)` (`group_not_identifiable_perm`),
     universal negation witness whenever `∃ g : G, g + g ≠ 0`, and reusable `WithoutReplacement`
     PAC bound `group_withoutReplacement_pac_bound`.
   * Concrete instantiations to the Boolean hypercube / multi-bit XOR `Fin d → ZMod 2` (characteristic 2,
     `|G| = 2^d`, coordinate-permutation automorphisms `d! ≤ |Aut G|`, non-identifiability for `d ≥ 2`)
     and product abelian groups `ZMod p₁ × ZMod p₂` (`|G| = p₁ * p₂`, `φ(p₁) * φ(p₂) ≤ |Aut G|`).

2. **Online / Streaming & Adversarial Regret (`StreamContext` & `AdvOnlineContext`):**
   * Genuine multiclass Majority / Halving algorithm (`halvingVersionSpace`, `halvingPredict`,
     `halvingLearner`) with exact mistake bound `2 ^ M ≤ |H|` and `M ≤ Nat.log 2 |H|`
     (`halving_mistake_bound`) on every realizable adversarial sequence, linked directly to both
     `AdvOnlineContext.worstCaseRegret` and `StreamContext.regret`.
   * Direct instantiations to Task 1 (`task1_online_adversarial_mistake_bound`: `2 ^ M ≤ p! / φ(p)`,
     `M ≤ p * (Nat.log 2 p + 1)`) and Task 2 (`task2_online_adversarial_mistake_bound`:
     `2 ^ M ≤ (p! * q!) / 2`, `M ≤ p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)`).
   * General adaptive-adversary shattering lower bound `adversarial_online_mistake_lower_bound`
     (`onlineMistakeCount = d` and `d ≤ minimaxRegret`), plus explicit Task-1 oblivious shattering
     of size `(p - 1) / 4` (`task1_shattered_set`) and sharp adaptive-adversary lower bound forcing
     `p - 3` mistakes (`task1_adversarial_online_mistake_lower_bound`, beating `(p - 1) / 2` for `p ≥ 5`).

3. **Non-IID Dependent / Block-Mixing Sampling (`BlockMixingSampling`):**
   * `BlockSubsampledLaw`: `τ`-spaced subsampled block independence (`n_eff = n / τ`), proved
     equivalent to `Sampling.IID` at `τ = 1` (`blockSubsampledLaw_one_iff_iid`), implied by
     `Sampling.MDependent (τ - 1)` with identical marginals (`mDependent_blockSubsampledLaw`), and
     strictly generalizing IID via the explicit `blockCorrelatedLaw` witness (`blockCorrelatedLaw_not_iid`).
   * `blockMixing_finite_class_zero_empRisk_bound` (`≤ |H| * exp (-(n / τ) * ε)`), approximate
     `β`-mixing TV extension `betaMixing_finite_class_zero_empRisk_bound`, and instantiations to
     Task 1 (PAC + sharp `Θ(τ * p log p)` exact recovery) and Task 2 (PAC).

4. **Asymptotic `Filter.Tendsto` Scaling Laws (`ScaleContext`):**
   * Sharp phase transition as `p → ∞` along `Filter.atTop`:
     supercritical `8 * p * log (4 * p²) ≤ n(p) ≤ p²` drives both `task1WoRFailureProb` and
     `task1WoRMinimaxErr` to `0` (`task1_scaling_law_supercritical_tendsto_zero`), while subcritical
     `n(p) ≤ (p / 24) * log (p - 1)` keeps `task1WoRMinimaxErr ≥ 1 / 4` eventually
     (`task1_scaling_law_subcritical_lower_bound`), packaged with an explicit `ScaleContext`
     (`task1_scaleContext_phase_transition`).

5. **Transfer Learning & Low-Rank / Head Adaptation (`AdaptContext`, Gauge-Fixed Stage-1 Backbone):**
   * **Explicit gauge-fixing assumption:** requires a gauge-fixed pretrained Stage-1 backbone
     (`fourierQuadMLP π_in`) supplying exact `π_in` (Task-1 input-output equivalence alone only
     identifies `π_in` up to `(ZMod p)ˣ` of order `p - 1`, leaving `(p - 1) / 2` distinct unit
     scalings for Task 2's order-2 carry-seam stabilizer!).
   * Adapted Stage-2 folding head (`foldModMatrix p q π_in π_out`, `p * q` params, rank `≤ q`,
     sparsity `nnz = p`).
   * `transfer_task1_to_task2_hypothesis_card`: exact adapted class cardinality `q!`, strictly
     smaller than `(p! * q!) / 2` by exact factor `p! / 2`.
   * `transfer_task1_to_task2_sample_complexity`: every distinct `π_out₁ ≠ π_out₂` disagrees on
     `≥ 2 * p * (p / q)` pairs (`disagreeFrac ≥ 1 / q`), yielding exact recovery under BOTH
     `WithoutReplacement` and `IID` at `n ≥ q * log (q! / δ)` (and `n ≥ q² * log (q / δ)`) —
     completely independent of `p`!
   * `transfer_beats_scratch_task2`, `transfer_beats_scratch_sample_separation`, and
     `transfer_beats_scratch_unbounded_ratio`: explicit double separation (factor-`p` parameter
     savings + `O(q² log (q / δ))` vs from-scratch `Ω(p log p)` minimax lower bound + unbounded
     separation as `p → ∞` + exact `AdaptContext` zero-risk witness). -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal Topology

namespace OpenTheory.Generative.ExpandedAssumptionsTheory

open OpenTheory.Assumptions
open OpenTheory.Assumptions.Instances.RelabelledModularAddition
open OpenTheory.Assumptions.Instances.FoldedModularAddition
open OpenTheory.Generative
open OpenTheory.Generative.FiniteWithoutReplacement
open OpenTheory.Generative.RelabelledModAdd
open OpenTheory.Generative.RelabelledModAddSampling
open OpenTheory.Generative.FoldedModAdd
open OpenTheory.Probability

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

/-- **Theorem 1A (Exact Orbit–Stabilizer Equivalence for Any Abelian Group `G`):**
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

/-- **Theorem 1A' (Exact Stabilizer Group Isomorphism):** for every abelian group `G`, the
stabilizer subgroup `groupTargetStabilizer G` is canonically isomorphic to
`Multiplicative (AddAut G)`. -/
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

/-- **Theorem 1B (Exact Orbit–Stabilizer Theorem for Any Finite Abelian Group `G`):**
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

/-- Quotient form of `card_groupHypothesisClass`:
`Nat.card (groupHypothesisClass G) = (Fintype.card G).factorial / Fintype.card (AddAut G)`. -/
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

/-- **Theorem 1C (Non-Identifiability of `π` for Any Abelian Group with `|Aut G| ≥ 2`):**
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

/-- Negation witness corollary of Theorem 1C: whenever `G` is not of exponent 2
(`∃ g : G, g + g ≠ 0`), negation `x ↦ -x` is a non-trivial automorphism, so `2 ≤ |Aut G|` and
`π` is non-identifiable from the table. -/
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

/-- **Theorem 1D (Reusable `WithoutReplacement` Finite-Class PAC Bound for Any Finite Abelian
Group `G`):** for any `1 ≤ n ≤ |G|²`, `0 < ε`, and `WithoutReplacement` sample law, the probability
that any hypothesis in `groupHypothesisClass G` fits the sample with population risk `> ε` is at
most `(|G|! / |Aut G|) * exp (-n * ε)`. -/
theorem group_withoutReplacement_pac_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (π : Equiv.Perm G) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ Fintype.card G * Fintype.card G)
    {S : Measure (Fin n → (G × G) × G)}
    (hS : Sampling.WithoutReplacement (relabelGroupTask π) S)
    {ε : ℝ} (hε : 0 < ε) :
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
    (relabelGroupTask_deterministic π) hS (groupHypothesisFinset G) hε

/-! ### Concrete Instantiation 1: Boolean Hypercube / Multi-Bit XOR (`Fin d → ZMod 2`) -/

/-- Exact cardinality of the `d`-dimensional Boolean hypercube `(ZMod 2)^d`. -/
theorem xorHypercube_card (d : ℕ) :
    Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Characteristic-2 identity: on `(ZMod 2)^d`, every element is self-inverse (`x + x = 0`), so
negation is the identity automorphism. -/
theorem xorHypercube_add_self (d : ℕ) (x : Fin d → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> decide

/-- Unlabelled group addition on `Fin d → ZMod 2` coincides coordinatewise with bitwise XOR. -/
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

/-- Every coordinate permutation induces a distinct automorphism of `(ZMod 2)^d`, so
`d! ≤ |Aut((ZMod 2)^d)|`. -/
theorem xorHypercube_aut_card_ge_factorial (d : ℕ) :
    d.factorial ≤ Fintype.card (AddAut (Fin d → ZMod 2)) := by
  have hle := Fintype.card_le_of_injective (coordPermAddAut d) (coordPermAddAut_injective d)
  simpa [Fintype.card_perm, Fintype.card_fin] using hle

/-- **Boolean Hypercube XOR Non-Identifiability (`d ≥ 2`):** even though negation is trivial in
characteristic 2, swapping coordinates yields a non-trivial automorphism, so `π` is non-identifiable
from the XOR table for every `d ≥ 2`. -/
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

/-- Exact cardinality of the product abelian group `ZMod p₁ × ZMod p₂`. -/
theorem prodZMod_card (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Fintype.card (ZMod p₁ × ZMod p₂) = p₁ * p₂ := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

/-- Componentwise unit multiplication `(u₁, u₂) ∈ (ZMod p₁)ˣ × (ZMod p₂)ˣ` as an additive
automorphism of `ZMod p₁ × ZMod p₂`. -/
def prodUnitAddAut {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (u : (ZMod p₁)ˣ × (ZMod p₂)ˣ) : AddAut (ZMod p₁ × ZMod p₂) :=
  AddEquiv.prodCongr
    { toEquiv := unitMulPerm u.1
      map_add' := fun x y => by simp [mul_add] }
    { toEquiv := unitMulPerm u.2
      map_add' := fun x y => by simp [mul_add] }

theorem prodUnitAddAut_injective (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Function.Injective (prodUnitAddAut (p₁ := p₁) (p₂ := p₂)) := by
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h
  have h1 := congrArg (fun (φ : AddAut (ZMod p₁ × ZMod p₂)) => (φ (1, 0)).1) h
  have h2 := congrArg (fun (φ : AddAut (ZMod p₁ × ZMod p₂)) => (φ (0, 1)).2) h
  change u₁.val * 1 = v₁.val * 1 at h1
  change u₂.val * 1 = v₂.val * 1 at h2
  rw [mul_one, mul_one] at h1 h2
  exact Prod.ext (Units.ext h1) (Units.ext h2)

/-- Product-group automorphism lower bound: `φ(p₁) * φ(p₂) ≤ |Aut(ZMod p₁ × ZMod p₂)|`. -/
theorem prodZMod_aut_card_ge_totient (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] :
    Nat.totient p₁ * Nat.totient p₂ ≤ Fintype.card (AddAut (ZMod p₁ × ZMod p₂)) := by
  have hle := Fintype.card_le_of_injective (prodUnitAddAut (p₁ := p₁) (p₂ := p₂))
    (prodUnitAddAut_injective p₁ p₂)
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hle
  exact hle

/-- Corollary: `Nat.card (groupHypothesisClass (ZMod p₁ × ZMod p₂)) * (φ(p₁) * φ(p₂)) ≤ (p₁ * p₂)!`. -/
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

/-! ## Section 2: Online / Streaming & Adversarial Regret (`StreamContext` & `AdvOnlineContext`) -/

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

/-- Realizable adversarial online learning context (`AdvOnlineContext`) for a finite class `H`
under `0-1` mistake loss. -/
def realizableAdvOnlineContext (H : Finset (X → Y)) : AdvOnlineContext X Y Y (X → Y) where
  model f x := f x
  loss o y := if o = y then 0 else 1
  admissibleSeqs T := {seq | ∃ h ∈ H, ∀ t : Fin T, h (seq t).1 = (seq t).2}
  comparatorClass := (H : Set (X → Y))

/-- Finite Task-1 hypothesis class `hypothesisClass p` as a `Finset`. -/
def task1HypothesisFinset (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p → ZMod p) :=
  Finset.univ.image (relabelTarget (p := p))

theorem task1HypothesisFinset_nonempty (p : ℕ) [NeZero p] :
    (task1HypothesisFinset p).Nonempty :=
  ⟨relabelTarget 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩

theorem foldedHypothesisFinset_nonempty (p q_out : ℕ) [NeZero p] [NeZero q_out] :
    (foldedHypothesisFinset p q_out).Nonempty :=
  ⟨relabelFoldedTarget 1 1, Finset.mem_image_of_mem _ (Finset.mem_univ (1, 1))⟩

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

/-- **Theorem 2A (Adversarial Halving Mistake Bound):** on EVERY realizable sequence
`seq : Fin T → X × Y` (zero IID assumption, arbitrary adversary), the Halving algorithm makes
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

/-- Exact link between `onlineMistakeCount` and `AdvOnlineContext.seqRegret` for `0-1` loss. -/
theorem realizableAdvOnlineContext_seqRegret_le_mistakeCount (H : Finset (X → Y))
    (L : (t : ℕ) → (Fin t → X × Y) → (X → Y)) {T : ℕ} (seq : Fin T → X × Y) (θ : X → Y) :
    (realizableAdvOnlineContext H).seqRegret L T seq θ ≤ (onlineMistakeCount L seq : ℝ) := by
  unfold AdvOnlineContext.seqRegret realizableAdvOnlineContext onlineMistakeCount
  dsimp only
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

/-- **`AdvOnlineContext` Worst-Case Regret Upper Bound:** the Halving algorithm achieves
worst-case adversarial regret at most `Nat.log 2 H.card` over EVERY horizon `T`. -/
theorem halving_advOnline_worstCaseRegret_le (H : Finset (X → Y)) (hH : H.Nonempty) (T : ℕ) :
    (realizableAdvOnlineContext H).worstCaseRegret (halvingLearner H hH) T ≤
      ENNReal.ofReal (Nat.log 2 H.card : ℝ) := by
  unfold AdvOnlineContext.worstCaseRegret
  refine iSup₂_le fun seq hseq => iSup₂_le fun θ _ => ENNReal.ofReal_le_ofReal ?_
  have h1 := realizableAdvOnlineContext_seqRegret_le_mistakeCount H (halvingLearner H hH) seq θ
  have h2 : (onlineMistakeCount (halvingLearner H hH) seq : ℝ) ≤ (Nat.log 2 H.card : ℝ) := by
    exact_mod_cast (halving_mistake_bound H hH seq hseq).2
  exact h1.trans h2

/-- **`StreamContext` Realizable Regret Upper Bound:** any `StreamContext` using `halvingLearner`
and `0-1` loss achieves cumulative loss and regret at most `Nat.log 2 H.card` on every realizable
stream trajectory `ω : ℕ → X × Y`. -/
theorem halving_streamContext_regret_le [MeasurableSpace X] [MeasurableSpace Y]
    (H : Finset (X → Y)) (hH : H.Nonempty)
    (ctx : StreamContext X Y Y (X → Y))
    (hmodel : ctx.model = fun f x => f x)
    (hloss : ctx.loss = fun o y => if o = y then 0 else 1)
    (hlearn : ctx.learner = halvingLearner H hH)
    (ω : ℕ → X × Y) (T : ℕ)
    (hreal : ∃ hstar ∈ H, ∀ t : Fin T, hstar (ω t.val).1 = (ω t.val).2)
    (θ : X → Y) :
    ctx.cumLoss ω T ≤ (Nat.log 2 H.card : ℝ) ∧ ctx.regret ω T θ ≤ (Nat.log 2 H.card : ℝ) := by
  let seq : Fin T → X × Y := fun t => ω t.val
  have hbound := (halving_mistake_bound H hH seq hreal).2
  have hcum : ctx.cumLoss ω T = (onlineMistakeCount (halvingLearner H hH) seq : ℝ) := by
    unfold StreamContext.cumLoss onlineMistakeCount
    rw [hmodel, hloss, hlearn]
    have hpt : ∀ t : Fin T,
        (if halvingLearner H hH t.val (fun i : Fin t.val => ω i.val) (ω t.val).1 = (ω t.val).2
          then (0 : ℝ) else 1) =
        (if halvingLearner H hH t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩)
            (seq t).1 ≠ (seq t).2 then (1 : ℝ) else 0) := by
      intro t
      by_cases h : halvingLearner H hH t.val (fun i : Fin t.val => ω i.val) (ω t.val).1 =
          (ω t.val).2 <;> simp [seq, h]
    simp_rw [hpt, Finset.sum_boole]
  have hcomp_nn : (0 : ℝ) ≤ ctx.comparatorLoss ω T θ := by
    unfold StreamContext.comparatorLoss
    rw [hloss]
    exact Finset.sum_nonneg fun t _ => by dsimp only; split_ifs <;> norm_num
  have hle : ctx.cumLoss ω T ≤ (Nat.log 2 H.card : ℝ) := by
    rw [hcum]
    exact_mod_cast hbound
  exact ⟨hle, by unfold StreamContext.regret; linarith⟩

/-- Helper natural-number log bound: `Nat.log 2 (m ^ m) ≤ m * (Nat.log 2 m + 1)`. -/
private theorem nat_log_two_pow_self_le (m : ℕ) :
    Nat.log 2 (m ^ m) ≤ m * (Nat.log 2 m + 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hpow : m ^ m < 2 ^ (m * (Nat.log 2 m + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left hlt hm
    exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) (pow_ne_zero m hm)).mpr hpow)

private theorem factorial_le_pow_nat (m : ℕ) : m.factorial ≤ m ^ m := by
  have haux : ∀ k : ℕ, k ≤ m → k.factorial ≤ m ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (Nat.le_of_succ_le hk))
  exact haux m le_rfl

/-- **Theorem 2B (Task-1 Adversarial Online Mistake Bound — `O(p log p)`):**
on ANY realizable adversarial sequence for relabelled modular addition modulo `p`, the Halving
algorithm makes `M` mistakes satisfying `2 ^ M ≤ p! / φ(p)`, `M ≤ Nat.log 2 (p! / φ(p))`,
and `M ≤ p * (Nat.log 2 p + 1)`. -/
theorem task1_online_adversarial_mistake_bound (p : ℕ) [NeZero p]
    {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod p)
    (hreal : ∃ f ∈ hypothesisClass p, ∀ t : Fin T, f (seq t).1 = (seq t).2) :
    2 ^ onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p.factorial / Nat.totient p ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        Nat.log 2 (p.factorial / Nat.totient p) ∧
      onlineMistakeCount
        (halvingLearner (task1HypothesisFinset p) (task1HypothesisFinset_nonempty p)) seq ≤
        p * (Nat.log 2 p + 1) := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p := by
    have himg : (task1HypothesisFinset p).card = Nat.card (hypothesisClass p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext f
      simp [task1HypothesisFinset, hypothesisClass, Set.mem_range]
    rw [himg, card_hypothesisClass p]
  have hrealH : ∃ hstar ∈ task1HypothesisFinset p, ∀ t : Fin T, hstar (seq t).1 = (seq t).2 := by
    obtain ⟨f, hf, hfit⟩ := hreal
    exact ⟨f, by simpa [task1HypothesisFinset, hypothesisClass, Set.mem_range] using hf, hfit⟩
  obtain ⟨hpow, hlog⟩ := halving_mistake_bound (task1HypothesisFinset p)
    (task1HypothesisFinset_nonempty p) seq hrealH
  rw [hcard] at hpow hlog
  have hle_pow : p.factorial / Nat.totient p ≤ p ^ p :=
    (Nat.div_le_self _ _).trans (factorial_le_pow_nat p)
  have hlog_le : Nat.log 2 (p.factorial / Nat.totient p) ≤ p * (Nat.log 2 p + 1) :=
    (Nat.log_mono_right hle_pow).trans (nat_log_two_pow_self_le p)
  exact ⟨hpow, hlog, hlog.trans hlog_le⟩

/-- **Theorem 2B' (Task-2 Adversarial Online Mistake Bound — `O(p log p + q log q)`):**
for primes `q < p`, on ANY realizable adversarial sequence for folded modular addition, the Halving
algorithm makes `M` mistakes satisfying `2 ^ M ≤ (p! * q!) / 2`, `M ≤ Nat.log 2 ((p! * q!) / 2)`,
and `M ≤ p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)`. -/
theorem task2_online_adversarial_mistake_bound {p q : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p)
    {T : ℕ} (seq : Fin T → (ZMod p × ZMod p) × ZMod q)
    (hreal : ∃ f ∈ foldedHypothesisClass p q, ∀ t : Fin T, f (seq t).1 = (seq t).2) :
    2 ^ onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        (p.factorial * q.factorial) / 2 ∧
      onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        Nat.log 2 ((p.factorial * q.factorial) / 2) ∧
      onlineMistakeCount
        (halvingLearner (foldedHypothesisFinset p q) (foldedHypothesisFinset_nonempty p q)) seq ≤
        p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) := by
  have hcard : (foldedHypothesisFinset p q).card = (p.factorial * q.factorial) / 2 :=
    card_foldedHypothesisFinset_prime hp hq hqp
  have hrealH : ∃ hstar ∈ foldedHypothesisFinset p q, ∀ t : Fin T, hstar (seq t).1 = (seq t).2 := by
    obtain ⟨f, hf, hfit⟩ := hreal
    exact ⟨f, (mem_foldedHypothesisFinset f).mpr hf, hfit⟩
  obtain ⟨hpow, hlog⟩ := halving_mistake_bound (foldedHypothesisFinset p q)
    (foldedHypothesisFinset_nonempty p q) seq hrealH
  rw [hcard] at hpow hlog
  have hltp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hltq : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hpp : p ^ p < 2 ^ (p * (Nat.log 2 p + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hltp (NeZero.ne p)
  have hqq : q ^ q < 2 ^ (q * (Nat.log 2 q + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hltq (NeZero.ne q)
  have hprod_lt : (p.factorial * q.factorial) / 2 <
      2 ^ (p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) := by
    calc (p.factorial * q.factorial) / 2
        ≤ p.factorial * q.factorial := Nat.div_le_self _ _
      _ ≤ p ^ p * q ^ q := Nat.mul_le_mul (factorial_le_pow_nat p) (factorial_le_pow_nat q)
      _ < 2 ^ (p * (Nat.log 2 p + 1)) * 2 ^ (q * (Nat.log 2 q + 1)) :=
          Nat.mul_lt_mul_of_lt_of_lt hpp hqq
      _ = 2 ^ (p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1)) := (pow_add 2 _ _).symm
  have hlog_le : Nat.log 2 ((p.factorial * q.factorial) / 2) ≤
      p * (Nat.log 2 p + 1) + q * (Nat.log 2 q + 1) := by
    by_cases h0 : (p.factorial * q.factorial) / 2 = 0
    · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hprod_lt)
  exact ⟨hpow, hlog, hlog.trans hlog_le⟩

/-- **Theorem 2C (General Adversarial Online Mistake Lower Bound via Shattering):**
for any concept class `H : Set (X → Y)` shattering `d` inputs `pts : Fin d → X` with respect to
distinct label pairs `pair : Fin d → Y × Y` (`∀ i, (pair i).1 ≠ (pair i).2`), EVERY deterministic
causal online learner `L` suffers `onlineMistakeCount L seq = d` on an explicitly constructed
realizable adversarial sequence `seq : Fin d → X × Y`. -/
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

/-- Minimax regret corollary of Theorem 2C on `AdvOnlineContext`: any shattered set of size `d`
forces `ENNReal.ofReal (d : ℝ) ≤ (realizableAdvOnlineContext H).minimaxRegret Set.univ d`. -/
theorem adversarial_online_minimaxRegret_ge (H : Finset (X → Y)) {d : ℕ}
    (pts : Fin d → X) (pair : Fin d → Y × Y)
    (hne : ∀ i : Fin d, (pair i).1 ≠ (pair i).2)
    (hshat : ∀ b : Fin d → Bool, ∃ h ∈ H,
      ∀ i : Fin d, h (pts i) = if b i then (pair i).2 else (pair i).1) :
    ENNReal.ofReal (d : ℝ) ≤ (realizableAdvOnlineContext H).minimaxRegret Set.univ d := by
  unfold AdvOnlineContext.minimaxRegret
  refine le_iInf₂ fun L _ => ?_
  obtain ⟨seq, ⟨hstar, hhstarH, hhstar_fit⟩, hmis⟩ :=
    adversarial_online_mistake_lower_bound (H : Set (X → Y)) pts pair hne hshat L
  have hadm : seq ∈ (realizableAdvOnlineContext H).admissibleSeqs d :=
    ⟨hstar, hhstarH, hhstar_fit⟩
  have hreg : (realizableAdvOnlineContext H).seqRegret L d seq hstar = (d : ℝ) := by
    unfold AdvOnlineContext.seqRegret realizableAdvOnlineContext
    dsimp only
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
      = ENNReal.ofReal ((realizableAdvOnlineContext H).seqRegret L d seq hstar) := by rw [hreg]
    _ ≤ (realizableAdvOnlineContext H).worstCaseRegret L d := by
        unfold AdvOnlineContext.worstCaseRegret
        exact le_iSup₂_of_le seq hadm
          (le_iSup₂ (f := fun θ (_ : θ ∈ (realizableAdvOnlineContext H).comparatorClass) =>
            ENNReal.ofReal ((realizableAdvOnlineContext H).seqRegret L d seq θ)) hstar hhstarH)

/-- Explicit shattered input points of size `(p - 1) / 4` for Task 1. -/
def task1ShatteredPts (p : ℕ) [NeZero p] : Fin ((p - 1) / 4) → ZMod p × ZMod p :=
  fun i => (((2 * ((p - 1) / 4) : ℕ) : ZMod p), ((1 + 2 * i.val : ℕ) : ZMod p))

/-- Explicit shattered output label pairs of size `(p - 1) / 4` for Task 1. -/
def task1ShatteredPair (p : ℕ) [NeZero p] : Fin ((p - 1) / 4) → ZMod p × ZMod p :=
  fun i =>
    (((2 * ((p - 1) / 4) + 1 + 2 * i.val : ℕ) : ZMod p),
      ((2 * ((p - 1) / 4) + 2 + 2 * i.val : ℕ) : ZMod p))

/-- **Task-1 Explicit Oblivious Shattered Set of Size `d = (p - 1) / 4`:**
fixing the base interval `{0, ..., 2 * d}` and toggling `d` disjoint pairs
`(2 * d + 1 + 2 * i, 2 * d + 2 + 2 * i)` via disjoint transpositions shatters `task1ShatteredPts p`
across `hypothesisClass p`. -/
theorem task1_shattered_set (p : ℕ) [NeZero p] :
    (∀ i : Fin ((p - 1) / 4), (task1ShatteredPair p i).1 ≠ (task1ShatteredPair p i).2) ∧
      ∀ b : Fin ((p - 1) / 4) → Bool, ∃ f ∈ hypothesisClass p,
        ∀ i : Fin ((p - 1) / 4),
          f (task1ShatteredPts p i) =
            if b i then (task1ShatteredPair p i).2 else (task1ShatteredPair p i).1 := by
  set d : ℕ := (p - 1) / 4
  have h4d : 4 * d < p := by
    have hp0 : 0 < p := NeZero.pos p
    dsimp only [d]
    omega
  constructor
  · intro i heq
    have hv := congrArg ZMod.val heq
    have hlt1 : 2 * d + 1 + 2 * i.val < p := by omega
    have hlt2 : 2 * d + 2 + 2 * i.val < p := by omega
    dsimp only [task1ShatteredPair] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    omega
  · intro b
    let swapFn : ZMod p → ZMod p := fun x =>
      if hge : 2 * d + 1 ≤ x.val then
        if hlt : (x.val - (2 * d + 1)) / 2 < d then
          if b ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ then
            if (x.val - (2 * d + 1)) % 2 = 0 then ((x.val + 1 : ℕ) : ZMod p)
            else ((x.val - 1 : ℕ) : ZMod p)
          else x
        else x
      else x
    have hswap_invol : ∀ x : ZMod p, swapFn (swapFn x) = x := by
      intro x
      dsimp only [swapFn]
      by_cases hge : 2 * d + 1 ≤ x.val
      · simp only [hge, ↓reduceDIte]
        by_cases hlt : (x.val - (2 * d + 1)) / 2 < d
        · simp only [hlt, ↓reduceDIte]
          by_cases hbi : b ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ = true
          · simp only [hbi, ↓reduceIte]
            by_cases heven : (x.val - (2 * d + 1)) % 2 = 0
            · simp only [heven, ↓reduceIte]
              have hxlt : x.val + 1 < p := by omega
              have hv : (((x.val + 1 : ℕ) : ZMod p)).val = x.val + 1 := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
              have hge' : 2 * d + 1 ≤ x.val + 1 := by omega
              have hdiv : (x.val + 1 - (2 * d + 1)) / 2 = (x.val - (2 * d + 1)) / 2 := by omega
              have hlt' : (x.val + 1 - (2 * d + 1)) / 2 < d := by rw [hdiv]; exact hlt
              have hmod' : ¬ (x.val + 1 - (2 * d + 1)) % 2 = 0 := by omega
              have hidx' : (⟨(x.val + 1 - (2 * d + 1)) / 2, hlt'⟩ : Fin d) =
                  ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ := Fin.ext hdiv
              simp only [hv, hge', hlt', ↓reduceDIte, hidx', hbi, hmod', ↓reduceIte,
                Nat.add_sub_cancel, ZMod.natCast_zmod_val]
            · simp only [heven, ↓reduceIte]
              have hxlt : x.val - 1 < p := by have := ZMod.val_lt x; omega
              have hv : (((x.val - 1 : ℕ) : ZMod p)).val = x.val - 1 := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
              have hge' : 2 * d + 1 ≤ x.val - 1 := by omega
              have hdiv : (x.val - 1 - (2 * d + 1)) / 2 = (x.val - (2 * d + 1)) / 2 := by omega
              have hlt' : (x.val - 1 - (2 * d + 1)) / 2 < d := by rw [hdiv]; exact hlt
              have hmod' : (x.val - 1 - (2 * d + 1)) % 2 = 0 := by omega
              have hidx' : (⟨(x.val - 1 - (2 * d + 1)) / 2, hlt'⟩ : Fin d) =
                  ⟨(x.val - (2 * d + 1)) / 2, hlt⟩ := Fin.ext hdiv
              have hsubadd : x.val - 1 + 1 = x.val := by omega
              simp only [hv, hge', hlt', ↓reduceDIte, hidx', hbi, hmod', ↓reduceIte,
                hsubadd, ZMod.natCast_zmod_val]
          · simp only [hbi, Bool.false_eq_true, ↓reduceIte, hge, hlt, ↓reduceDIte]
        · simp only [hlt, hge, ↓reduceDIte]
      · simp only [hge, ↓reduceDIte]
    let π : Equiv.Perm (ZMod p) :=
      { toFun := swapFn
        invFun := swapFn
        left_inv := hswap_invol
        right_inv := hswap_invol }
    refine ⟨relabelTarget π, ⟨π, rfl⟩, fun i => ?_⟩
    have ha_val : ((2 * d : ℕ) : ZMod p).val = 2 * d := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hb_val : ((1 + 2 * i.val : ℕ) : ZMod p).val = 1 + 2 * i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hfix_a : π.symm ((2 * d : ℕ) : ZMod p) = ((2 * d : ℕ) : ZMod p) := by
      change swapFn ((2 * d : ℕ) : ZMod p) = _
      dsimp only [swapFn]
      have hnot : ¬ (2 * d + 1 ≤ ((2 * d : ℕ) : ZMod p).val) := by rw [ha_val]; omega
      simp only [hnot, ↓reduceDIte]
    have hfix_b : π.symm ((1 + 2 * i.val : ℕ) : ZMod p) = ((1 + 2 * i.val : ℕ) : ZMod p) := by
      change swapFn ((1 + 2 * i.val : ℕ) : ZMod p) = _
      dsimp only [swapFn]
      have hnot : ¬ (2 * d + 1 ≤ ((1 + 2 * i.val : ℕ) : ZMod p).val) := by rw [hb_val]; omega
      simp only [hnot, ↓reduceDIte]
    have hsum : ((2 * d : ℕ) : ZMod p) + ((1 + 2 * i.val : ℕ) : ZMod p) =
        ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p) := by
      push_cast; ring
    change π (π.symm ((2 * d : ℕ) : ZMod p) + π.symm ((1 + 2 * i.val : ℕ) : ZMod p)) =
      if b i then ((2 * d + 2 + 2 * i.val : ℕ) : ZMod p)
      else ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p)
    rw [hfix_a, hfix_b, hsum]
    change swapFn ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p) = _
    have hu_val : ((2 * d + 1 + 2 * i.val : ℕ) : ZMod p).val = 2 * d + 1 + 2 * i.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hge : 2 * d + 1 ≤ 2 * d + 1 + 2 * i.val := by omega
    have hdiv : (2 * d + 1 + 2 * i.val - (2 * d + 1)) / 2 = i.val := by omega
    have hlt : (2 * d + 1 + 2 * i.val - (2 * d + 1)) / 2 < d := by rw [hdiv]; exact i.isLt
    have hmod : (2 * d + 1 + 2 * i.val - (2 * d + 1)) % 2 = 0 := by omega
    have hidx : (⟨(2 * d + 1 + 2 * i.val - (2 * d + 1)) / 2, hlt⟩ : Fin d) = i := Fin.ext hdiv
    dsimp only [swapFn]
    simp only [hu_val, hge, hlt, ↓reduceDIte, hidx]
    by_cases hbi : b i = true
    · simp only [hbi, hmod, ↓reduceIte]
      congr 1
      omega
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte]

/-- **Task-1 Sharp Adaptive-Adversary Online Lower Bound (`p - 3` mistakes, strictly beating
`⌊(p - 1)/2⌋` for every `p ≥ 5`):**
for EVERY deterministic online learner `L` on `ZMod p × ZMod p → ZMod p`, an adaptive adversary
querying the generator chain `(1, y_0), (1, y_1), ..., (1, y_{p-4})` while selecting an unused
symbol `y_{t+1} ≠ L_pred` forces `p - 3` mistakes on a sequence realizable by `hypothesisClass p`. -/
theorem task1_adversarial_online_mistake_lower_bound (p : ℕ) [NeZero p] (hp : 4 ≤ p)
    (L : (t : ℕ) → (Fin t → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p)) :
    ∃ seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p,
      (∃ f ∈ hypothesisClass p, ∀ t : Fin (p - 3), f (seq t).1 = (seq t).2) ∧
      onlineMistakeCount L seq = p - 3 := by
  have h01 : (0 : ZMod p) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    have h1 : (1 : ZMod p).val = 1 := by
      have : ((1 : ℕ) : ZMod p).val = 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      simpa using this
    rw [ZMod.val_zero, h1] at hv
    omega
  have hchain : ∀ k : ℕ, (hk : k ≤ p - 3) →
      ∃ vals : Fin (k + 2) → ZMod p,
        vals ⟨0, by omega⟩ = 0 ∧
        vals ⟨1, by omega⟩ = 1 ∧
        Function.Injective vals ∧
        ∀ t : Fin k,
          let seq_k : Fin k → (ZMod p × ZMod p) × ZMod p :=
            fun j => (((1 : ZMod p), vals ⟨j.val + 1, by omega⟩), vals ⟨j.val + 2, by omega⟩)
          L t.val (fun i : Fin t.val => seq_k ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq_k t).1 ≠
            (seq_k t).2 := by
    intro k
    induction k with
    | zero =>
      intro _
      let vals0 : Fin 2 → ZMod p := fun i => if i.val = 0 then 0 else 1
      refine ⟨vals0, rfl, rfl, ?_, fun t => t.elim0⟩
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01
      · exact absurd hij.symm h01
      · rfl
    | succ m ih =>
      intro hm1
      obtain ⟨vals_m, h0, h1, hinj, hmis⟩ := ih (Nat.le_of_succ_le hm1)
      let seq_m : Fin m → (ZMod p × ZMod p) × ZMod p :=
        fun j => (((1 : ZMod p), vals_m ⟨j.val + 1, by omega⟩), vals_m ⟨j.val + 2, by omega⟩)
      let pred : ZMod p := L m seq_m (1, vals_m ⟨m + 1, by omega⟩)
      let forbidden : Finset (ZMod p) := (Finset.univ.image vals_m) ∪ {pred}
      have hforb_lt : forbidden.card < (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card]
        calc forbidden.card
            ≤ (Finset.univ.image vals_m).card + ({pred} : Finset (ZMod p)).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.univ : Finset (Fin (m + 2))).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = m + 3 := by rw [Finset.card_univ, Fintype.card_fin]
          _ < p := by omega
      obtain ⟨y_new, -, hy_notmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
      have hy_fresh : ∀ j : Fin (m + 2), vals_m j ≠ y_new := by
        intro j hEq
        exact hy_notmem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq⟩))
      have hy_ne_pred : pred ≠ y_new := by
        intro hEq
        exact hy_notmem (Finset.mem_union_right _ (Finset.mem_singleton.mpr hEq.symm))
      let vals_s : Fin (m + 3) → ZMod p := fun i =>
        if hi : i.val < m + 2 then vals_m ⟨i.val, hi⟩ else y_new
      refine ⟨vals_s, ?_, ?_, ?_, ?_⟩
      · have hlt0 : 0 < m + 2 := by omega
        change (if hi : 0 < m + 2 then vals_m ⟨0, hi⟩ else y_new) = 0
        simp only [hlt0, ↓reduceDIte]
        exact h0
      · have hlt1 : 1 < m + 2 := by omega
        change (if hi : 1 < m + 2 then vals_m ⟨1, hi⟩ else y_new) = 1
        simp only [hlt1, ↓reduceDIte]
        exact h1
      · intro i j hij
        by_cases hi : i.val < m + 2 <;> by_cases hj : j.val < m + 2
        · simp only [vals_s, hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (Fin.mk.inj (hinj hij))
        · simp only [vals_s, hi, hj, ↓reduceDIte] at hij
          exact absurd hij (hy_fresh ⟨i.val, hi⟩)
        · simp only [vals_s, hi, hj, ↓reduceDIte] at hij
          exact absurd hij.symm (hy_fresh ⟨j.val, hj⟩)
        · exact Fin.ext (by omega)
      · intro t
        dsimp only
        by_cases ht : t.val < m
        · have hpref :
              (fun i : Fin t.val =>
                (((1 : ZMod p), vals_s ⟨i.val + 1, by omega⟩), vals_s ⟨i.val + 2, by omega⟩)) =
              (fun i : Fin t.val => seq_m ⟨i.val, lt_trans i.isLt ht⟩) := by
            funext i
            have hi1 : i.val + 1 < m + 2 := by omega
            have hi2 : i.val + 2 < m + 2 := by omega
            simp only [vals_s, seq_m, hi1, hi2, ↓reduceDIte]
          have ht1 : t.val + 1 < m + 2 := by omega
          have ht2 : t.val + 2 < m + 2 := by omega
          rw [hpref]
          simp only [vals_s, ht1, ht2, ↓reduceDIte]
          exact hmis ⟨t.val, ht⟩
        · have htm : t.val = m := by omega
          cases t with
          | mk tv htv =>
            dsimp only at htm
            subst tv
            have hpref :
                (fun i : Fin m =>
                  (((1 : ZMod p), vals_s ⟨i.val + 1, by omega⟩), vals_s ⟨i.val + 2, by omega⟩)) =
                seq_m := by
              funext i
              have hi1 : i.val + 1 < m + 2 := by omega
              have hi2 : i.val + 2 < m + 2 := by omega
              simp only [vals_s, seq_m, hi1, hi2, ↓reduceDIte]
            rw [hpref]
            have h1lt : m + 1 < m + 2 := by omega
            have h2nlt : ¬ (m + 2 < m + 2) := by omega
            simp only [vals_s, h1lt, h2nlt, ↓reduceDIte]
            exact hy_ne_pred
  obtain ⟨vals, _, h1, hinj, hmis⟩ := hchain (p - 3) le_rfl
  have hrem : (Finset.univ.image vals).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨y_last, -, hy_last⟩ := Finset.exists_mem_notMem_of_card_lt_card hrem
  let full : Fin p → ZMod p := fun i =>
    if hi : i.val < p - 3 + 2 then vals ⟨i.val, hi⟩ else y_last
  have hfull_inj : Function.Injective full := by
    intro i j hij
    by_cases hi : i.val < p - 3 + 2 <;> by_cases hj : j.val < p - 3 + 2
    · simp only [full, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (hinj hij))
    · simp only [full, hi, hj, ↓reduceDIte] at hij
      exact absurd (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩) hy_last
    · simp only [full, hi, hj, ↓reduceDIte] at hij
      exact absurd (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩) hy_last
    · exact Fin.ext (by omega)
  let π : Equiv.Perm (ZMod p) :=
    (ModArithArchitectures.zmodEquivFin p).trans
      (Equiv.ofBijective full
        ((Fintype.bijective_iff_injective_and_card full).mpr
          ⟨hfull_inj, by rw [Fintype.card_fin, ZMod.card]⟩))
  let seq : Fin (p - 3) → (ZMod p × ZMod p) × ZMod p :=
    fun j => (((1 : ZMod p), vals ⟨j.val + 1, by omega⟩), vals ⟨j.val + 2, by omega⟩)
  refine ⟨seq, ⟨relabelTarget π, ⟨π, rfl⟩, fun t => ?_⟩, ?_⟩
  · have hpi_apply : ∀ k : ℕ, (hk : k < p - 3 + 2) → π ((k : ℕ) : ZMod p) = vals ⟨k, hk⟩ := by
      intro k hk
      have hkp : k < p := by omega
      change full (ModArithArchitectures.zmodEquivFin p ((k : ℕ) : ZMod p)) = vals ⟨k, hk⟩
      have hv : (ModArithArchitectures.zmodEquivFin p ((k : ℕ) : ZMod p)).val = k := by
        simp [ModArithArchitectures.zmodEquivFin, ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
      dsimp only [full]
      have hlt : (ModArithArchitectures.zmodEquivFin p ((k : ℕ) : ZMod p)).val < p - 3 + 2 :=
        hv.symm ▸ hk
      simp only [hlt, ↓reduceDIte]
      congr 1
      exact Fin.ext hv
    have hpi1 : π 1 = 1 := by
      have h := hpi_apply 1 (by omega)
      rw [h1] at h
      simpa using h
    have hsym1 : π.symm 1 = 1 := by
      apply π.injective
      rw [π.apply_symm_apply, hpi1]
    have hsym_t1 : π.symm (vals ⟨t.val + 1, by omega⟩) = ((t.val + 1 : ℕ) : ZMod p) := by
      apply π.injective
      rw [π.apply_symm_apply, hpi_apply (t.val + 1) (by omega)]
    have hadd : (1 : ZMod p) + ((t.val + 1 : ℕ) : ZMod p) = ((t.val + 2 : ℕ) : ZMod p) := by
      push_cast; ring
    simp only [seq, relabelTarget, hsym1, hsym_t1, hadd]
    exact hpi_apply (t.val + 2) (by omega)
  · unfold onlineMistakeCount
    trans (Finset.univ : Finset (Fin (p - 3))).card
    · apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hmis t
    · rw [Finset.card_univ, Fintype.card_fin]

/-- Minimax regret corollary on `AdvOnlineContext` for Task 1:
for every `p ≥ 4`, `minimaxRegret` at horizon `p - 3` is at least `p - 3` (which is
`≥ (p - 1) / 2` for every `p ≥ 5`). -/
theorem task1_advOnline_minimaxRegret_ge (p : ℕ) [NeZero p] (hp : 4 ≤ p) :
    ENNReal.ofReal ((p - 3 : ℕ) : ℝ) ≤
      (realizableAdvOnlineContext (task1HypothesisFinset p)).minimaxRegret Set.univ (p - 3) := by
  unfold AdvOnlineContext.minimaxRegret
  refine le_iInf₂ fun L _ => ?_
  obtain ⟨seq, ⟨hstar, hhstarH, hhstar_fit⟩, hmis⟩ :=
    task1_adversarial_online_mistake_lower_bound p hp L
  have hhstarFin : hstar ∈ task1HypothesisFinset p := by
    simpa [task1HypothesisFinset, hypothesisClass, Set.mem_range] using hhstarH
  have hadm : seq ∈ (realizableAdvOnlineContext (task1HypothesisFinset p)).admissibleSeqs (p - 3) :=
    ⟨hstar, hhstarFin, hhstar_fit⟩
  have hreg :
      (realizableAdvOnlineContext (task1HypothesisFinset p)).seqRegret L (p - 3) seq hstar =
        ((p - 3 : ℕ) : ℝ) := by
    unfold AdvOnlineContext.seqRegret realizableAdvOnlineContext
    dsimp only
    have hcomp0 : ∑ t : Fin (p - 3),
        (@ite ℝ (hstar (seq t).1 = (seq t).2) (Classical.propDecidable _) 0 1) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [hhstar_fit t]
    have hcum :
        (∑ t : Fin (p - 3),
          @ite ℝ (L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2) (Classical.propDecidable _) 0 1) = (onlineMistakeCount L seq : ℝ) := by
      unfold onlineMistakeCount
      have hpt : ∀ t : Fin (p - 3),
          (@ite ℝ (L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2) (Classical.propDecidable _) 0 1) =
          (if L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 ≠
            (seq t).2 then (1 : ℝ) else 0) := by
        intro t
        by_cases h : L t.val (fun i : Fin t.val => seq ⟨i.val, lt_trans i.isLt t.isLt⟩) (seq t).1 =
            (seq t).2 <;> simp [h]
      simp_rw [hpt, Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcum, hcomp0, sub_zero, hmis]
  calc ENNReal.ofReal ((p - 3 : ℕ) : ℝ)
      = ENNReal.ofReal
          ((realizableAdvOnlineContext (task1HypothesisFinset p)).seqRegret L (p - 3) seq hstar) := by
        rw [hreg]
    _ ≤ (realizableAdvOnlineContext (task1HypothesisFinset p)).worstCaseRegret L (p - 3) := by
        unfold AdvOnlineContext.worstCaseRegret
        exact le_iSup₂_of_le seq hadm
          (le_iSup₂ (f := fun θ
            (_ : θ ∈ (realizableAdvOnlineContext (task1HypothesisFinset p)).comparatorClass) =>
            ENNReal.ofReal
              ((realizableAdvOnlineContext (task1HypothesisFinset p)).seqRegret L (p - 3) seq θ))
            hstar hhstarFin)

end OnlineAdversarial

/-! ## Section 3: Non-IID Dependent / Block-Mixing Sampling (`BlockMixingSampling`) -/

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

/-- **`τ`-Block-Mixing / Block-Subsampled Law (`BlockSubsampledLaw`):**
a (potentially strongly dependent / Markov-chain) dataset law `S` on `Fin n → X × Y` whose
`τ`-spaced subsample `0, τ, ..., ((n / τ) - 1) * τ` is IID with one-example law `ρ`, yielding
effective sample size `n_eff = n / τ`. -/
def BlockSubsampledLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (ρ : Measure (X × Y)) (τ : ℕ) (hτ : 1 ≤ τ) (S : Measure (Fin n → X × Y)) : Prop :=
  S.map (blockSubsample n τ hτ) = StatLean.StatisticalLearning.sampleLaw ρ (n / τ)

/-- Every IID law satisfies `BlockSubsampledLaw` for every block spacing `τ ≥ 1`. -/
theorem blockSubsampledLaw_of_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {S : Measure (Fin n → X × Y)}
    (hS : Sampling.IID ρ S) (τ : ℕ) (hτ : 1 ≤ τ) :
    BlockSubsampledLaw ρ τ hτ S := by
  unfold BlockSubsampledLaw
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
`BlockSubsampledLaw ρ 1 (le_refl 1) S ↔ Sampling.IID ρ S`. -/
theorem blockSubsampledLaw_one_iff_iid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {S : Measure (Fin n → X × Y)} :
    BlockSubsampledLaw ρ 1 (le_refl 1) S ↔ Sampling.IID ρ S := by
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
    exact blockSubsampledLaw_of_iid hS 1 (le_refl 1)

/-- **`(τ - 1)`-Dependence Implies `BlockSubsampledLaw`:** any probability dataset law `S`
satisfying `Assumptions.Sampling.MDependent (τ - 1) S` whose `τ`-spaced marginals equal `ρ`
automatically satisfies `BlockSubsampledLaw ρ τ hτ S`. -/
theorem mDependent_blockSubsampledLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n τ : ℕ} (hτ : 1 ≤ τ) {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    {S : Measure (Fin n → X × Y)} [IsProbabilityMeasure S]
    (hdep : Sampling.MDependent (τ - 1) S)
    (hmarg : ∀ j : Fin (n / τ), S.map (fun d => d (blockSubsampleIdx hτ j)) = ρ) :
    BlockSubsampledLaw ρ τ hτ S := by
  unfold BlockSubsampledLaw StatLean.StatisticalLearning.sampleLaw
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
    (ρ : Measure (X × Y)) (n τ : ℕ) (hτ : 1 ≤ τ) : Measure (Fin n → X × Y) :=
  (StatLean.StatisticalLearning.sampleLaw ρ ((n + τ - 1) / τ)).map (blockExpand n τ hτ)

/-- `blockCorrelatedLaw` satisfies `BlockSubsampledLaw ρ τ hτ` for every `n, τ ≥ 1`. -/
theorem blockCorrelatedLaw_blockSubsampledLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (n τ : ℕ) (hτ : 1 ≤ τ) :
    BlockSubsampledLaw ρ τ hτ (blockCorrelatedLaw ρ n τ hτ) := by
  unfold BlockSubsampledLaw blockCorrelatedLaw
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
    StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) m
        {d | ∀ j : Fin m, h (d j).1 = (d j).2} ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ) * (P_X {x | h x ≠ fstar x}).toReal)) := by
  let ρ : Measure (X × Y) := dataLaw P_X κ
  have hprob_ρ : IsProbabilityMeasure ρ := by unfold ρ dataLaw; infer_instance
  have hρ_eq : ρ = P_X.map (fun x => (x, fstar x)) := by
    unfold ρ dataLaw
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

/-- **Theorem 3A (Block-Mixing Finite-Class Generalization Bound):**
for a `τ`-block-mixing dependent dataset law `S` of length `n` (`BlockSubsampledLaw (dataLaw P_X κ) τ hτ S`),
`Pr_S[∃ h ∈ H, (∀ i, h (d i).1 = (d i).2) ∧ ε < (P_X {x | h x ≠ fstar x}).toReal]`
`≤ |H| * exp (-(n / τ) * ε)` (exact effective sample size `n_eff = n / τ`). -/
theorem blockMixing_finite_class_zero_empRisk_bound {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : Measure X} [IsProbabilityMeasure P_X]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar)
    {n τ : ℕ} (hτ : 1 ≤ τ) {S : Measure (Fin n → X × Y)}
    (hS : BlockSubsampledLaw (dataLaw P_X κ) τ hτ S)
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
    _ = StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ) Esub := by rw [hS]
    _ ≤ ∑ h ∈ Hbad, StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ)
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
    μ s ≤ ν s + Probability.tvDist μ ν := by
  have habs := abs_measure_real_sub_le_tvDist_toReal μ ν hs
  have hreal : (μ s).toReal ≤ (ν s).toReal + (Probability.tvDist μ ν).toReal := by
    have h1 := (abs_le.mp habs).2
    linarith
  have h1 := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal (measure_ne_top μ s),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top ν s),
    ENNReal.ofReal_toReal (tvDist_ne_top μ ν)] at h1
  exact h1

/-- **Approximate `β`-Mixing Extension (Markov Chains with Total-Variation Mixing Error `β`):**
if the `τ`-spaced subsample of a dependent process `S` is within total variation distance `β` of
`sampleLaw (dataLaw P_X κ) (n / τ)`, then the failure probability is at most
`|H| * exp (-(n / τ) * ε) + β`. -/
theorem betaMixing_finite_class_zero_empRisk_bound {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_X : Measure X} [IsProbabilityMeasure P_X]
    {κ : Kernel X Y} [IsMarkovKernel κ] {fstar : X → Y}
    (hf : Task.Deterministic κ fstar)
    {n τ : ℕ} (hτ : 1 ≤ τ) {S : Measure (Fin n → X × Y)} [IsFiniteMeasure S]
    {β : ℝ≥0∞}
    (hmix : Probability.tvDist (S.map (blockSubsample n τ hτ))
      (StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ)) ≤ β)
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
  have _ : IsProbabilityMeasure (dataLaw P_X κ) := by unfold dataLaw; infer_instance
  have _ : IsProbabilityMeasure (StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ)) := by
    unfold StatLean.StatisticalLearning.sampleLaw; infer_instance
  have _ : IsFiniteMeasure (S.map (blockSubsample n τ hτ)) :=
    Measure.isFiniteMeasure_map S (blockSubsample n τ hτ)
  have hiid_le : StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ) Esub ≤
      ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
    calc StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ) Esub
        ≤ ∑ h ∈ Hbad, StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ)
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
    _ ≤ StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ) Esub +
          Probability.tvDist (S.map (blockSubsample n τ hτ))
            (StatLean.StatisticalLearning.sampleLaw (dataLaw P_X κ) (n / τ)) :=
        measure_le_add_tvDist _ _ hEsub_meas
    _ ≤ ENNReal.ofReal ((H.card : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) + β :=
        add_le_add hiid_le hmix

/-- **Task-1 Block-Mixing PAC Bound:** under any `τ`-block-mixing law with marginal
`iidExampleLaw p π`, failure at risk `> ε` has probability at most
`(p! / φ(p)) * exp (-(n / τ) * ε)`. -/
theorem task1_blockMixing_pac_bound {p n τ : ℕ} [NeZero p] (hτ : 1 ≤ τ)
    (π : Equiv.Perm (ZMod p)) {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : BlockSubsampledLaw (iidExampleLaw p π) τ hτ S) (ε : ℝ) :
    S {d | ∃ f ∈ hypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelTarget π)} ≤
      ENNReal.ofReal
        ((((p.factorial / Nat.totient p : ℕ) : ℝ)) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  have hcard : (task1HypothesisFinset p).card = p.factorial / Nat.totient p := by
    have himg : (task1HypothesisFinset p).card = Nat.card (hypothesisClass p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext f; simp [task1HypothesisFinset, hypothesisClass, Set.mem_range]
    rw [himg, card_hypothesisClass p]
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelTarget π)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ task1HypothesisFinset p, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelTarget π x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ hypothesisClass p ↔ f ∈ task1HypothesisFinset p := by
      simp [task1HypothesisFinset, hypothesisClass, Set.mem_range]
    have hfrac : ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        {x | f x ≠ relabelTarget π x}).toReal = disagreeFrac f (relabelTarget π) := by
      have htd := taskDist_uniformOn_eq_disagreeFrac f (relabelTarget π)
      unfold taskDist at htd
      rw [htd, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]
    rw [hmem, hfrac]
  rw [hEq, ← hcard]
  exact blockMixing_finite_class_zero_empRisk_bound
    (P_X := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelTask_deterministic π) hτ hS (task1HypothesisFinset p) ε

/-- **Task-1 Sharp `Θ(τ * p log p)` Block-Mixing Exact Recovery Bound:**
under any `τ`-block-mixing law with marginal `iidExampleLaw p π`, exact recovery holds with
probability at least `1 - δ` whenever `8 * p * log (4 * p / δ) ≤ n / τ`. -/
theorem task1_blockMixing_exact_recovery_bound {p n τ : ℕ} [NeZero p]
    (hp : 2 ≤ p) (hτ : 1 ≤ τ) (π : Equiv.Perm (ZMod p))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod p)}
    (hS : BlockSubsampledLaw (iidExampleLaw p π) τ hτ S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / δ) ≤ ((n / τ : ℕ) : ℝ)) :
    S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
        ∀ i : Fin n, f (d i).1 = (d i).2} ≤ ENNReal.ofReal δ := by
  let Hwrong : Finset (ZMod p × ZMod p → ZMod p) :=
    (task1HypothesisFinset p).filter (fun f => f ≠ relabelTarget π)
  let Esub : Set (Fin (n / τ) → (ZMod p × ZMod p) × ZMod p) :=
    ⋃ f ∈ Hwrong, {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2}
  have hEsub_meas : MeasurableSet Esub :=
    MeasurableSet.biUnion (Finset.countable_toSet Hwrong) fun f _ => measurableSet_zero_empRisk f
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i : Fin n, f (d i).1 = (d i).2} ⊆
        blockSubsample n τ hτ ⁻¹' Esub := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    have hfmem : f ∈ Hwrong := Finset.mem_filter.mpr
      ⟨by simpa [task1HypothesisFinset, hypothesisClass, Set.mem_range] using hfH, hfne⟩
    exact Set.mem_biUnion hfmem (fun j => hfit (blockSubsampleIdx hτ j))
  calc S {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧
            ∀ i : Fin n, f (d i).1 = (d i).2}
      ≤ S (blockSubsample n τ hτ ⁻¹' Esub) := measure_mono hsub
    _ = (S.map (blockSubsample n τ hτ)) Esub :=
        (Measure.map_apply (measurable_blockSubsample n τ hτ) hEsub_meas).symm
    _ = iidDatasetLaw p π (n / τ) Esub := by rw [hS]; rfl
    _ ≤ ∑ f ∈ Hwrong, iidDatasetLaw p π (n / τ)
          {d' | ∀ j : Fin (n / τ), f (d' j).1 = (d' j).2} := measure_biUnion_finset_le _ _
    _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-((n / τ : ℕ) : ℝ) *
          disagreeFrac f (relabelTarget π))) :=
        Finset.sum_le_sum fun f _ => iid_zero_empErr_le_exp π (n / τ) f
    _ ≤ ENNReal.ofReal δ :=
        stratified_exp_sum_le hp π hδ0 hδ1 hsample

/-- **Task-2 Block-Mixing PAC Bound:** for primes `q < p` and any `τ`-block-mixing law with
marginal `foldedIidExampleLaw p q π_in π_out`, failure at risk `> ε` has probability at most
`((p! * q!) / 2) * exp (-(n / τ) * ε)`. -/
theorem task2_blockMixing_pac_bound {p q n τ : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hτ : 1 ≤ τ)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q)}
    (hS : BlockSubsampledLaw (foldedIidExampleLaw p q π_in π_out) τ hτ S)
    (ε : ℝ) :
    S {d | ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
        ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} ≤
      ENNReal.ofReal
        ((((p.factorial * q.factorial) / 2 : ℕ) : ℝ) * Real.exp (-((n / τ : ℕ) : ℝ) * ε)) := by
  have hcard : (foldedHypothesisFinset p q).card = (p.factorial * q.factorial) / 2 :=
    card_foldedHypothesisFinset_prime hp hq hqp
  have hEq :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ foldedHypothesisClass p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < disagreeFrac f (relabelFoldedTarget π_in π_out)} =
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ foldedHypothesisFinset p q, (∀ i : Fin n, f (d i).1 = (d i).2) ∧
            ε < ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
              {x | f x ≠ relabelFoldedTarget π_in π_out x}).toReal} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun f => ?_
    have hmem : f ∈ foldedHypothesisClass p q ↔ f ∈ foldedHypothesisFinset p q :=
      (mem_foldedHypothesisFinset f).symm
    have hfrac : ((uniformOn (Set.univ : Set (ZMod p × ZMod p)))
        {x | f x ≠ relabelFoldedTarget π_in π_out x}).toReal =
        disagreeFrac f (relabelFoldedTarget π_in π_out) := by
      have htd := taskDist_uniformOn_eq_disagreeFrac f (relabelFoldedTarget π_in π_out)
      unfold taskDist at htd
      rw [htd, ENNReal.toReal_ofReal (disagreeFrac_nonneg _ _)]
    rw [hmem, hfrac]
  rw [hEq, ← hcard]
  exact blockMixing_finite_class_zero_empRisk_bound
    (P_X := uniformOn (Set.univ : Set (ZMod p × ZMod p)))
    (relabelFoldedTask_deterministic π_in π_out) hτ hS (foldedHypothesisFinset p q) ε

end BlockMixingSampling

/-! ## Section 4: Asymptotic `Filter.Tendsto` Scaling Laws (`ScaleContext`) -/

section ScalingLaws

/-- Canonical `WithoutReplacement` dataset law for Task 1 at modulus `p`, permutation `π`, and
sample size `n`. -/
def task1WoRLaw (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    Measure (Fin n → (ZMod p × ZMod p) × ZMod p) :=
  (uniformOn {x : Fin n → ZMod p × ZMod p | Function.Injective x}).bind
    (Sampling.labelled (relabelTask π))

theorem task1WoRLaw_withoutReplacement (p : ℕ) [NeZero p] (π : Equiv.Perm (ZMod p)) (n : ℕ) :
    Sampling.WithoutReplacement (relabelTask π) (task1WoRLaw p π n) :=
  rfl

/-- Worst-case `WithoutReplacement` ambiguity / failure probability across all relabellings
`π ∈ Equiv.Perm (ZMod p)` at modulus `p` and sample size `n`. -/
def task1WoRFailureProb (p n : ℕ) : ℝ≥0∞ :=
  if hp : 2 ≤ p then
    letI : NeZero p := ⟨by omega⟩
    ⨆ π : Equiv.Perm (ZMod p),
      task1WoRLaw p π n
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2}
  else 0

/-- Exact algorithm-independent minimax exact-recovery error probability under `WithoutReplacement`
at modulus `p` and sample size `n`. -/
def task1WoRMinimaxErr (p n : ℕ) : ℝ≥0∞ :=
  if hp : 2 ≤ p then
    letI : NeZero p := ⟨by omega⟩
    ⨅ A : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p),
      ⨆ π : Equiv.Perm (ZMod p),
        task1WoRLaw p π n {d | A d ≠ relabelTarget π}
  else 0

/-- Realizable-consistent ERM witnesses that minimax exact-recovery error is always bounded above
by the ambiguity probability `task1WoRFailureProb`. -/
theorem task1WoRMinimaxErr_le_failureProb (p n : ℕ) :
    task1WoRMinimaxErr p n ≤ task1WoRFailureProb p n := by
  unfold task1WoRMinimaxErr task1WoRFailureProb
  split_ifs with hp
  · have : NeZero p := ⟨by omega⟩
    let erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → (ZMod p × ZMod p → ZMod p) := fun d =>
      if h : ∃ f ∈ hypothesisClass p, ∀ i, f (d i).1 = (d i).2 then h.choose else relabelTarget 1
    refine iInf_le_of_le erm (iSup_mono fun π => ?_)
    have hfull : task1WoRLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = 0 := by
      rw [withoutReplacement_deterministic_eq_map (relabelTask_deterministic π)
            (task1WoRLaw_withoutReplacement p π n),
          Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
      have hempty : (fun x : Fin n → ZMod p × ZMod p => fun i => (x i, relabelTarget π (x i))) ⁻¹'
          {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} = ∅ := by
        ext x; simp
      rw [hempty, measure_empty]
    have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod p |
          (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ⊆
        {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} := by
      rintro d ⟨hreal, hne⟩
      have hex : ∃ f ∈ hypothesisClass p, ∀ i, f (d i).1 = (d i).2 :=
        ⟨relabelTarget π, ⟨π, rfl⟩, fun i => (hreal i).symm⟩
      have herm_eq : erm d = hex.choose := by simp only [erm, hex, ↓reduceDIte]
      exact ⟨erm d, herm_eq ▸ hex.choose_spec.1, hne, herm_eq ▸ hex.choose_spec.2⟩
    have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod p | erm d ≠ relabelTarget π} ⊆
        {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧ erm d ≠ relabelTarget π} ∪
          {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} := by
      intro d hd
      by_cases hr : ∀ i, (d i).2 = relabelTarget π (d i).1
      · exact Or.inl ⟨hr, hd⟩
      · exact Or.inr hr
    calc task1WoRLaw p π n {d | erm d ≠ relabelTarget π}
        ≤ task1WoRLaw p π n ({d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧
              erm d ≠ relabelTarget π} ∪
            {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1}) := measure_mono hcov
      _ ≤ task1WoRLaw p π n {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧
              erm d ≠ relabelTarget π} +
            task1WoRLaw p π n {d | ¬ ∀ i, (d i).2 = relabelTarget π (d i).1} :=
          measure_union_le _ _
      _ = task1WoRLaw p π n {d | (∀ i, (d i).2 = relabelTarget π (d i).1) ∧
              erm d ≠ relabelTarget π} := by rw [hfull, add_zero]
      _ ≤ task1WoRLaw p π n
            {d | ∃ f ∈ hypothesisClass p, f ≠ relabelTarget π ∧ ∀ i, f (d i).1 = (d i).2} :=
          measure_mono hsub
  · exact le_rfl

/-- **Theorem 4A (Supercritical Asymptotic Scaling Law — `Filter.Tendsto` to `0`):**
along `Filter.atTop` as `p → ∞`, for ANY supercritical sample schedule `n : ℕ → ℕ` eventually
satisfying `8 * p * log (4 * p * p) ≤ n p ≤ p²` (equivalently `16 * p * log (2 * p) ≤ n p ≤ p²`),
BOTH the ambiguity probability `task1WoRFailureProb p (n p)` and the exact minimax error
`task1WoRMinimaxErr p (n p)` satisfy `O(1 / p)` decay and tend to `0` in `ℝ≥0∞`. -/
theorem task1_scaling_law_supercritical_tendsto_zero (n : ℕ → ℕ)
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n p : ℝ) ∧ n p ≤ p * p) :
    Filter.Tendsto (fun p => task1WoRFailureProb p (n p)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (n p)) Filter.atTop (nhds 0) := by
  have hle_ev : ∀ᶠ p : ℕ in Filter.atTop,
      task1WoRFailureProb p (n p) ≤ ENNReal.ofReal (1 / (p : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hsuper] with p hp ⟨hsample, hnp2⟩
    have : NeZero p := ⟨by omega⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hδ0 : (0 : ℝ) < 1 / (p : ℝ) := div_pos one_pos hp_pos
    have hδ1 : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      exact_mod_cast (show 1 ≤ p by omega)
    have harg : 4 * (p : ℝ) / (1 / (p : ℝ)) = 4 * (p : ℝ) * (p : ℝ) := by
      field_simp [hp_pos.ne']
    have hsample' : 8 * (p : ℝ) * Real.log (4 * (p : ℝ) / (1 / (p : ℝ))) ≤ (n p : ℝ) := by
      rwa [harg]
    unfold task1WoRFailureProb
    simp only [hp, ↓reduceDIte]
    refine iSup_le fun π => ?_
    exact distance_stratified_recovery_bound hp π hnp2 hδ0 hδ1
      (task1WoRLaw_withoutReplacement p π (n p)) hsample'
  have hupper_tendsto :
      Filter.Tendsto (fun p : ℕ => ENNReal.ofReal (1 / (p : ℝ))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun p : ℕ => (1 : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hcont : Filter.Tendsto ENNReal.ofReal (nhds (0 : ℝ)) (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto
    rw [ENNReal.ofReal_zero] at hcont
    exact hcont.comp h0
  have hfail : Filter.Tendsto (fun p => task1WoRFailureProb p (n p)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
      (Filter.Eventually.of_forall fun _ => zero_le) hle_ev
  have hminimax : Filter.Tendsto (fun p => task1WoRMinimaxErr p (n p)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfail
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun p => task1WoRMinimaxErr_le_failureProb p (n p))
  exact ⟨hfail, hminimax⟩

/-- Prime-filter specialization of Theorem 4A: along primes `p → ∞`, supercritical failure
probability tends to `0`. -/
theorem task1_scaling_law_supercritical_primes_tendsto_zero (n : ℕ → ℕ)
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n p : ℝ) ∧ n p ≤ p * p) :
    Filter.Tendsto (fun p => task1WoRFailureProb p (n p))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | Nat.Prime p}) (nhds 0) :=
  (task1_scaling_law_supercritical_tendsto_zero n hsuper).1.mono_left inf_le_left

/-- **Theorem 4B (Subcritical Asymptotic Lower Bound):**
along `Filter.atTop`, for ANY subcritical sample schedule `n : ℕ → ℕ` eventually satisfying
`n p ≤ (p / 24) * log (p - 1)`, the algorithm-independent minimax exact-recovery error stays
eventually bounded below by `1 / 4` and therefore CANNOT tend to `0`. -/
theorem task1_scaling_law_subcritical_lower_bound (n : ℕ → ℕ)
    (hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ)) :
    (∀ᶠ p : ℕ in Filter.atTop, ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n p)) Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ p : ℕ in Filter.atTop,
      ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n p) := by
    filter_upwards [Filter.eventually_ge_atTop 17, hsub] with p hp17 hnp
    have hp2 : 2 ≤ p := by omega
    have : NeZero p := ⟨by omega⟩
    unfold task1WoRMinimaxErr
    simp only [hp2, ↓reduceDIte]
    refine le_iInf fun A => ?_
    exact withoutReplacement_minimax_exact_recovery_lower_bound hp17 hnp
      (fun π => task1WoRLaw p π (n p))
      (fun π => task1WoRLaw_withoutReplacement p π (n p)) A
  refine ⟨hev, fun htend => ?_⟩
  have hle0 : ENNReal.ofReal (1 / 4) ≤ 0 := ge_of_tendsto htend hev
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hle0 hpos

/-- Embedded Task-1 target function on `ℕ × ℕ → ℕ` at modulus `max p 1`. -/
def embeddedTask1Target (p : ℕ) (π : Equiv.Perm (ZMod (max p 1))) (x : ℕ × ℕ) : ℕ :=
  (relabelTarget π ((x.1 : ZMod (max p 1)), (x.2 : ZMod (max p 1)))).val

/-- Concrete `Assumptions.Generative.Contexts.ScaleContext` instantiating the `p → ∞` modular
addition scaling family along `Filter.atTop`. -/
def task1ScaleContext (n : ℕ → ℕ)
    (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1))) :
    ScaleContext ℕ (ℕ × ℕ) ℕ ℕ where
  limitFilter := Filter.atTop
  paramSpace p := Equiv.Perm (ZMod (max p 1))
  stateSpace p := Equiv.Perm (ZMod (max p 1))
  instMeasState _ := ⊤
  sampleSize := n
  setting p :=
    letI : NeZero (max p 1) := ⟨by omega⟩
    letI : MeasurableSpace (Equiv.Perm (ZMod (max p 1))) := ⊤
    { population :=
        (uniformOn (Set.univ : Set (ZMod (max p 1) × ZMod (max p 1)))).map
          (fun q => (q.1.val, q.2.val))
      task := Kernel.deterministic (embeddedTask1Target p (πs p)) (measurable_of_countable _)
      sampling := (task1WoRLaw (max p 1) (πs p) (n p)).map
        (fun d i => (((d i).1.1.val, (d i).1.2.val), (d i).2.val))
      model := fun π x => embeddedTask1Target p π x
      algorithm :=
        { init := Measure.dirac (πs p)
          step := fun _ _ u => Measure.dirac u
          params := id }
      loss := fun o y => if o = y then 0 else 1 }

/-- **Theorem 4C (`ScaleContext` Sharp Phase Transition):**
the `task1ScaleContext` family has identically zero realizable `classRiskCurve` (tending to `0`
along `limitFilter = Filter.atTop`), while exact recovery undergoes a sharp `n / (p log p)` phase
transition: `task1WoRMinimaxErr → 0` above `8 * p * log (4 * p²)` and stays `≥ 1 / 4` below
`(p / 24) * log (p - 1)`. -/
theorem task1_scaleContext_phase_transition (n_sup n_sub : ℕ → ℕ)
    (πs : ∀ p : ℕ, Equiv.Perm (ZMod (max p 1)))
    (hsuper : ∀ᶠ p : ℕ in Filter.atTop,
      8 * (p : ℝ) * Real.log (4 * (p : ℝ) * (p : ℝ)) ≤ (n_sup p : ℝ) ∧ n_sup p ≤ p * p)
    (hsub : ∀ᶠ p : ℕ in Filter.atTop,
      (n_sub p : ℝ) ≤ (p : ℝ) / 24 * Real.log ((p - 1 : ℕ) : ℝ)) :
    Filter.Tendsto (task1ScaleContext n_sup πs).classRiskCurve
        (task1ScaleContext n_sup πs).limitFilter (nhds 0) ∧
      Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sup p))
        (task1ScaleContext n_sup πs).limitFilter (nhds 0) ∧
      (∀ᶠ p : ℕ in (task1ScaleContext n_sub πs).limitFilter,
        ENNReal.ofReal (1 / 4) ≤ task1WoRMinimaxErr p (n_sub p)) ∧
      ¬ Filter.Tendsto (fun p => task1WoRMinimaxErr p (n_sub p))
        (task1ScaleContext n_sub πs).limitFilter (nhds 0) := by
  have hcurve0 : ∀ p : ℕ, (task1ScaleContext n_sup πs).classRiskCurve p = 0 := by
    intro p
    refine le_antisymm ?_ zero_le
    let _ : MeasurableSpace ((task1ScaleContext n_sup πs).stateSpace p) :=
      (task1ScaleContext n_sup πs).instMeasState p
    calc (task1ScaleContext n_sup πs).classRiskCurve p
        ≤ ennRisk ((task1ScaleContext n_sup πs).setting p) (πs p) :=
          ennClassRisk_le_ennRisk _ (πs p)
      _ = 0 := by
          unfold ennRisk Setting.law dataLaw task1ScaleContext
          dsimp only
          rw [Measure.lintegral_compProd (measurable_of_countable _)]
          have hinner : ∀ x : ℕ × ℕ,
              ∫⁻ y, ENNReal.ofReal (if embeddedTask1Target p (πs p) x = y then 0 else 1)
                ∂Kernel.deterministic (embeddedTask1Target p (πs p))
                  (measurable_of_countable _) x = 0 := by
            intro x
            rw [Kernel.deterministic_apply, lintegral_dirac' _ (measurable_of_countable _)]
            simp
          simp_rw [Setting.pointLoss, hinner]
          simp
  have hclass_tend : Filter.Tendsto (task1ScaleContext n_sup πs).classRiskCurve
      (task1ScaleContext n_sup πs).limitFilter (nhds 0) := by
    have hfun : (task1ScaleContext n_sup πs).classRiskCurve = fun _ => 0 := funext hcurve0
    rw [hfun]
    exact tendsto_const_nhds
  exact ⟨hclass_tend,
    (task1_scaling_law_supercritical_tendsto_zero n_sup hsuper).2,
    (task1_scaling_law_subcritical_lower_bound n_sub hsub).1,
    (task1_scaling_law_subcritical_lower_bound n_sub hsub).2⟩

end ScalingLaws

/-! ## Section 5: Transfer Learning & Low-Rank / Head Adaptation (`AdaptContext`) -/

section TransferAdaptation

/-- Hypothesis class for Task-2 head adaptation on top of a **gauge-fixed pretrained Stage-1
backbone supplying exact `π_in`**: only the output head permutation `π_out ∈ Equiv.Perm (ZMod q)`
is unknown.

**Important Gauge-Fixing Caveat:** Task-1 input-output equivalence alone only identifies `π_in` up
to the multiplicative unit group `(ZMod p)ˣ` of order `p - 1`, whereas Task 2's carry-seam
stabilizer has order `2` (`{±1}`), leaving `(p - 1) / 2` unit scalings unresolved by black-box
Task-1 supervision alone. This transfer class therefore explicitly assumes a gauge-fixed Stage-1
backbone supplying exact `π_in`. -/
def transferHypothesisClass (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) : Set (ZMod p × ZMod p → ZMod q) :=
  Set.range (fun π_out : Equiv.Perm (ZMod q) => relabelFoldedTarget π_in π_out)

/-- Finite `Finset` form of `transferHypothesisClass p q π_in`. -/
def transferHypothesisFinset (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) : Finset (ZMod p × ZMod p → ZMod q) :=
  Finset.univ.image (fun π_out : Equiv.Perm (ZMod q) => relabelFoldedTarget π_in π_out)

theorem mem_transferHypothesisFinset {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (f : ZMod p × ZMod p → ZMod q) :
    f ∈ transferHypothesisFinset p q π_in ↔ f ∈ transferHypothesisClass p q π_in := by
  simp [transferHypothesisFinset, transferHypothesisClass, Set.mem_range]

/-- Whenever `q ≤ p`, the map `π_out ↦ relabelFoldedTarget π_in π_out` is injective: knowing
`π_in` makes `π_out` uniquely identifiable from the folded table. -/
theorem relabelFoldedTarget_injective_out {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) :
    Function.Injective (fun π_out : Equiv.Perm (ZMod q) => relabelFoldedTarget π_in π_out) := by
  intro π_out₁ π_out₂ hEq
  ext y
  obtain ⟨s, hs⟩ := foldMod_surjective_of_le p q hqp y
  have hx := congrFun hEq (π_in s, π_in 0)
  simp only [relabelFoldedTarget, foldedModAdd, addMod, Equiv.symm_apply_apply, add_zero, hs] at hx
  exact hx

/-- **Theorem 5A (Adapted Hypothesis Class Cardinality & Compression Factor `p! / 2`):**
1. For any `q ≤ p`, `Nat.card (transferHypothesisClass p q π_in) = q.factorial`.
2. For primes `q < p`, `Nat.card (foldedHypothesisClass p q) = (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in)`
   and `Nat.card (transferHypothesisClass p q π_in) < Nat.card (foldedHypothesisClass p q)`. -/
theorem transfer_task1_to_task2_hypothesis_card {p q : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) :
    Nat.card (transferHypothesisClass p q π_in) = q.factorial ∧
      (transferHypothesisFinset p q π_in).card = q.factorial ∧
      (Nat.Prime p → Nat.Prime q → q < p →
        Nat.card (foldedHypothesisClass p q) =
          (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in) ∧
        Nat.card (transferHypothesisClass p q π_in) < Nat.card (foldedHypothesisClass p q)) := by
  have hfin : (transferHypothesisFinset p q π_in).card = q.factorial := by
    unfold transferHypothesisFinset
    rw [Finset.card_image_of_injective _ (relabelFoldedTarget_injective_out hqp π_in),
      Finset.card_univ, Fintype.card_perm, ZMod.card]
  have hnat : Nat.card (transferHypothesisClass p q π_in) = q.factorial := by
    have himg : (transferHypothesisFinset p q π_in).card =
        Nat.card (transferHypothesisClass p q π_in) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext f; simpa using mem_transferHypothesisFinset π_in f
    rw [← himg, hfin]
  refine ⟨hnat, hfin, fun hp hq hqlt => ?_⟩
  have h2p : 2 ≤ p := hp.two_le
  have h3p : 3 ≤ p := by have := hq.two_le; omega
  have hdvd : 2 ∣ p.factorial := by
    have h := Nat.factorial_dvd_factorial h2p
    simpa using h
  have hmul : Nat.card (foldedHypothesisClass p q) =
      (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in) := by
    rw [card_foldedHypothesisClass_prime p q hp hq hqlt, hnat, Nat.div_mul_right_comm hdvd]
  have hgt1 : 1 < p.factorial / 2 := by
    have h6 : 6 ≤ p.factorial := by
      change (3).factorial ≤ p.factorial
      exact Nat.factorial_le h3p
    omega
  have hlt : Nat.card (transferHypothesisClass p q π_in) <
      Nat.card (foldedHypothesisClass p q) := by
    rw [hmul]
    have hqpos : 0 < Nat.card (transferHypothesisClass p q π_in) := by
      rw [hnat]; exact Nat.factorial_pos q
    calc Nat.card (transferHypothesisClass p q π_in)
        = 1 * Nat.card (transferHypothesisClass p q π_in) := (one_mul _).symm
      _ < (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in) :=
          Nat.mul_lt_mul_of_pos_right hgt1 hqpos
  exact ⟨hmul, hlt⟩

/-- Any two distinct permutations of `ZMod q` disagree on at least two distinct outputs `y₁ ≠ y₂`. -/
private theorem exists_two_disagree_of_perm_ne {α : Type*} {σ₁ σ₂ : Equiv.Perm α} (hne : σ₁ ≠ σ₂) :
    ∃ y₁ y₂ : α, y₁ ≠ y₂ ∧ σ₁ y₁ ≠ σ₂ y₁ ∧ σ₁ y₂ ≠ σ₂ y₂ := by
  have hex : ∃ y₁ : α, σ₁ y₁ ≠ σ₂ y₁ := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨y₁, hy₁⟩ := hex
  let y₂ : α := σ₂.symm (σ₁ y₁)
  have hy21 : y₁ ≠ y₂ := by
    intro heq
    apply hy₁
    have h2 : σ₂ y₂ = σ₁ y₁ := σ₂.apply_symm_apply (σ₁ y₁)
    rw [← heq] at h2
    exact h2.symm
  have hy₂ : σ₁ y₂ ≠ σ₂ y₂ := by
    intro heq
    have h2 : σ₂ y₂ = σ₁ y₁ := σ₂.apply_symm_apply (σ₁ y₁)
    rw [h2] at heq
    exact hy21 (σ₁.injective heq).symm
  exact ⟨y₁, y₂, hy21, hy₁, hy₂⟩

/-- **Exact Transfer Disagreement Count Lower Bound:** for any `π_out₁ ≠ π_out₂`, the two adapted
Task-2 targets disagree on at least `2 * p * (p / q)` input pairs in `ZMod p × ZMod p`. -/
theorem transfer_disagreeCount_ge {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) {π_out₁ π_out₂ : Equiv.Perm (ZMod q)} (hne : π_out₁ ≠ π_out₂) :
    2 * p * (p / q) ≤
      disagreeCount (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) := by
  obtain ⟨y₁, y₂, hy12, hne₁, hne₂⟩ := exists_two_disagree_of_perm_ne hne
  let F₁ : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun x => relabelFoldedTarget π_in 1 x = y₁)
  let F₂ : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun x => relabelFoldedTarget π_in 1 x = y₂)
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hy12 (h1.symm.trans h2)
  have hsub : F₁ ∪ F₂ ⊆
      disagreeSet (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) := by
    intro x hx
    simp only [disagreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_union] at hx
    rcases hx with hx₁ | hx₂
    · have hy : foldedModAdd p q (π_in.symm x.1, π_in.symm x.2) = y₁ :=
        (Finset.mem_filter.mp hx₁).2
      simpa [relabelFoldedTarget, hy] using hne₁
    · have hy : foldedModAdd p q (π_in.symm x.1, π_in.symm x.2) = y₂ :=
        (Finset.mem_filter.mp hx₂).2
      simpa [relabelFoldedTarget, hy] using hne₂
  have hF₁ : p * (p / q) ≤ F₁.card := by
    have h := card_relabelFoldedTarget_total_fiber p q π_in 1 y₁
    change F₁.card = p * (p / q + if ((1 : Equiv.Perm (ZMod q)).symm y₁).val < p % q then 1 else 0)
      at h
    rw [h]
    exact Nat.mul_le_mul_left p (Nat.le_add_right _ _)
  have hF₂ : p * (p / q) ≤ F₂.card := by
    have h := card_relabelFoldedTarget_total_fiber p q π_in 1 y₂
    change F₂.card = p * (p / q + if ((1 : Equiv.Perm (ZMod q)).symm y₂).val < p % q then 1 else 0)
      at h
    rw [h]
    exact Nat.mul_le_mul_left p (Nat.le_add_right _ _)
  calc 2 * p * (p / q)
      = p * (p / q) + p * (p / q) := by ring
    _ ≤ F₁.card + F₂.card := Nat.add_le_add hF₁ hF₂
    _ = (F₁ ∪ F₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ disagreeCount (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) :=
        Finset.card_le_card hsub

/-- **Uniform `p`-Independent Transfer Disagreement Fraction (`≥ 1 / q`):**
for EVERY `q ≤ p` and distinct output heads `π_out₁ ≠ π_out₂`,
`1 / (q : ℝ) ≤ disagreeFrac (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂)`. -/
theorem transfer_disagreeFrac_ge {p q : ℕ} [NeZero p] [NeZero q] (hqp : q ≤ p)
    (π_in : Equiv.Perm (ZMod p)) {π_out₁ π_out₂ : Equiv.Perm (ZMod q)} (hne : π_out₁ ≠ π_out₂) :
    1 / (q : ℝ) ≤
      disagreeFrac (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiv_ge1 : 1 ≤ p / q := (Nat.le_div_iff_mul_le (NeZero.pos q)).mpr (by simpa using hqp)
  have hnat_bound : p ≤ 2 * (p / q) * q := by
    have hdm : q * (p / q) + p % q = p := Nat.div_add_mod p q
    have hrem : p % q < q := Nat.mod_lt p (NeZero.pos q)
    have h1 : q * (p / q) + q ≤ 2 * (p / q) * q := by
      have : 1 * q ≤ (p / q) * q := Nat.mul_le_mul_right q hdiv_ge1
      linarith
    omega
  have hcnt_ge : p * p ≤ q * disagreeCount (relabelFoldedTarget π_in π_out₁)
      (relabelFoldedTarget π_in π_out₂) := by
    calc p * p ≤ p * (2 * (p / q) * q) := Nat.mul_le_mul_left p hnat_bound
      _ = q * (2 * p * (p / q)) := by ring
      _ ≤ q * disagreeCount (relabelFoldedTarget π_in π_out₁) (relabelFoldedTarget π_in π_out₂) :=
          Nat.mul_le_mul_left q (transfer_disagreeCount_ge π_in hne)
  unfold disagreeFrac
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul,
    div_le_div_iff₀ hq_pos (mul_pos hp_pos hp_pos), one_mul]
  have hcntR : (p : ℝ) * (p : ℝ) ≤
      (q : ℝ) * (disagreeCount (relabelFoldedTarget π_in π_out₁)
        (relabelFoldedTarget π_in π_out₂) : ℝ) := by
    exact_mod_cast hcnt_ge
  linarith

private theorem mul_log_factorial_le_sq_log {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (m : ℝ) * Real.log ((m.factorial : ℝ) / δ) ≤
      (m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast factorial_le_pow_nat m
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hlog_fac : Real.log ((m.factorial : ℝ) / δ) ≤ (m : ℝ) * Real.log ((m : ℝ) / δ) := by
    calc Real.log ((m.factorial : ℝ) / δ)
        ≤ Real.log ((m : ℝ) ^ m / δ) :=
          Real.log_le_log (div_pos hfac_pos hδ0) (div_le_div_of_nonneg_right hfac_le hδ0.le)
      _ = Real.log ((m : ℝ) ^ m) + Real.log (1 / δ) := by
          rw [← Real.log_mul (pow_pos hm_pos m).ne' (div_pos one_pos hδ0).ne']
          congr 1; field_simp [hδ0.ne']
      _ = (m : ℝ) * Real.log (m : ℝ) + Real.log (1 / δ) := by rw [Real.log_pow]
      _ ≤ (m : ℝ) * Real.log (m : ℝ) + (m : ℝ) * Real.log (1 / δ) := by nlinarith
      _ = (m : ℝ) * (Real.log (m : ℝ) + Real.log (1 / δ)) := by ring
      _ = (m : ℝ) * Real.log ((m : ℝ) / δ) := by
          rw [← Real.log_mul hm_pos.ne' (div_pos one_pos hδ0).ne']
          congr 2; field_simp [hδ0.ne']
  calc (m : ℝ) * Real.log ((m.factorial : ℝ) / δ)
      ≤ (m : ℝ) * ((m : ℝ) * Real.log ((m : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left hlog_fac hm_pos.le
    _ = (m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ) := by ring

/-- **Theorem 5B (`p`-Independent Transfer Learning Exact-Recovery Sample Complexity):**
adapting ONLY the Stage-2 output head on top of a frozen pretrained Task-1 backbone `π_in` achieves
exact recovery with probability at least `1 - δ` under BOTH `Sampling.WithoutReplacement` AND
`Sampling.IID` at `n ≥ q * log (q! / δ)` (and in particular at `n ≥ q² * log (q / δ)` —
**completely independent of `p`**!). -/
theorem transfer_task1_to_task2_sample_complexity {p q n : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hsample : (q : ℝ) * Real.log ((q.factorial : ℝ) / δ) ≤ (n : ℝ)) :
    (∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
      n ≤ p * p →
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
      S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ) ∧
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ := by
  have hp_pos : 0 < p := NeZero.pos p
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hXcard : Fintype.card (ZMod p × ZMod p) = p * p := by rw [Fintype.card_prod, ZMod.card]
  have hXpos : 0 < Fintype.card (ZMod p × ZMod p) := by rw [hXcard]; exact Nat.mul_pos hp_pos hp_pos
  let Hwrong : Finset (ZMod p × ZMod p → ZMod q) :=
    (transferHypothesisFinset p q π_in).filter (fun f => f ≠ relabelFoldedTarget π_in π_out)
  have hHwrong_card : Hwrong.card ≤ q.factorial := by
    calc Hwrong.card ≤ (transferHypothesisFinset p q π_in).card := Finset.card_filter_le _ _
      _ = q.factorial := (transfer_task1_to_task2_hypothesis_card hqp π_in).2.1
  have hsep : ∀ f ∈ Hwrong, 1 / (q : ℝ) ≤ disagreeFrac f (relabelFoldedTarget π_in π_out) := by
    intro f hf
    have hfmem := (Finset.mem_filter.mp hf).1
    have hfne := (Finset.mem_filter.mp hf).2
    obtain ⟨π_out', -, rfl⟩ := Finset.mem_image.mp hfmem
    have hne : π_out' ≠ π_out := fun heq => hfne (heq ▸ rfl)
    exact transfer_disagreeFrac_ge hqp π_in hne
  have hexp_bound : (q.factorial : ℝ) * Real.exp (-(n : ℝ) * (1 / (q : ℝ))) ≤ δ := by
    have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hlog_le : Real.log ((q.factorial : ℝ) / δ) ≤ (n : ℝ) / (q : ℝ) :=
      (le_div_iff₀ hq_pos).mpr (by linarith)
    have harg : -(n : ℝ) * (1 / (q : ℝ)) ≤ -Real.log ((q.factorial : ℝ) / δ) := by
      have : -(n : ℝ) * (1 / (q : ℝ)) = -((n : ℝ) / (q : ℝ)) := by ring
      rw [this]; linarith
    calc (q.factorial : ℝ) * Real.exp (-(n : ℝ) * (1 / (q : ℝ)))
        ≤ (q.factorial : ℝ) * Real.exp (-Real.log ((q.factorial : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hfac_pos.le
      _ = (q.factorial : ℝ) * ((q.factorial : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hfac_pos hδ0)]
      _ = δ := by field_simp [hfac_pos.ne', hδ0.ne']
  have hsub :
      {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ⊆
        ⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2} := by
    rintro d ⟨f, hfH, hfne, hfit⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨(mem_transferHypothesisFinset π_in f).mpr hfH, hfne⟩) hfit
  have hsum_exp :
      ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
        disagreeFrac f (relabelFoldedTarget π_in π_out))) ≤ ENNReal.ofReal δ := by
    calc ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            disagreeFrac f (relabelFoldedTarget π_in π_out)))
        ≤ ∑ _f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) := by
          refine Finset.sum_le_sum fun f hf => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have h1 := hsep f hf
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = (Hwrong.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.factorial : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hHwrong_card) zero_le
      _ = ENNReal.ofReal ((q.factorial : ℝ) * Real.exp (-(n : ℝ) * (1 / (q : ℝ)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hexp_bound
  constructor
  · intro S hn2 hS
    have hnX : n ≤ Fintype.card (ZMod p × ZMod p) := hXcard ▸ hn2
    calc S {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2}
        ≤ S (⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2}) := measure_mono hsub
      _ ≤ ∑ f ∈ Hwrong, S {d | ∀ i, f (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            disagreeFrac f (relabelFoldedTarget π_in π_out))) :=
          Finset.sum_le_sum fun f _ =>
            withoutReplacement_zero_empRisk_le_exp hXpos hnX
              (relabelFoldedTask_deterministic π_in π_out) hS f
      _ ≤ ENNReal.ofReal δ := hsum_exp
  · calc foldedIidDatasetLaw p q π_in π_out n
          {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2}
        ≤ foldedIidDatasetLaw p q π_in π_out n
            (⋃ f ∈ Hwrong, {d | ∀ i, f (d i).1 = (d i).2}) := measure_mono hsub
      _ ≤ ∑ f ∈ Hwrong, foldedIidDatasetLaw p q π_in π_out n
            {d | ∀ i, f (d i).1 = (d i).2} := measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ Hwrong, ENNReal.ofReal (Real.exp (-(n : ℝ) *
            disagreeFrac f (relabelFoldedTarget π_in π_out))) := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [← foldedDisagreeFrac_eq_disagreeFrac]
          exact folded_iid_zero_empErr_le_exp π_in π_out n f
      _ ≤ ENNReal.ofReal δ := hsum_exp

/-- Explicit `O(q² log (q / δ))` (`p`-independent) specialization of Theorem 5B. -/
theorem transfer_task1_to_task2_sample_complexity_sq {p q n : ℕ} [NeZero p] [NeZero q]
    (hqp : q ≤ p) (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsample : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ)) :
    (∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
      n ≤ p * p →
      Sampling.WithoutReplacement (relabelFoldedTask π_in π_out) S →
      S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
        ENNReal.ofReal δ) ∧
    foldedIidDatasetLaw p q π_in π_out n
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} ≤
      ENNReal.ofReal δ :=
  transfer_task1_to_task2_sample_complexity hqp π_in π_out hδ0
    ((mul_log_factorial_le_sq_log (Nat.succ_le_of_lt (NeZero.pos q)) hδ0 hδ1).trans hsample)

/-- **Low-Rank Head Bound:** the column space of the Stage-2 folding head
`foldModMatrix p q π_in π_out : ZMod q → ZMod p → ℝ` has rank at most `q`. -/
theorem transfer_head_rank_le (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
          ModArithArchitectures.foldModMatrix p q π_in π_out y s))) ≤ q := by
  calc Module.finrank ℝ
          (Submodule.span ℝ (Set.range (fun s : ZMod p => fun y : ZMod q =>
            ModArithArchitectures.foldModMatrix p q π_in π_out y s)))
      ≤ Module.finrank ℝ (ZMod q → ℝ) := Submodule.finrank_le _
    _ = Fintype.card (ZMod q) := Module.finrank_pi ℝ
    _ = q := ZMod.card q

/-- Exact identity connecting `ModArithArchitectures.relabelFoldTarget` and
`FoldedModularAddition.relabelFoldedTarget`. -/
theorem relabelFoldTarget_eq_relabelFoldedTarget {p q : ℕ} [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) :
    ModArithArchitectures.relabelFoldTarget p q π_in π_out =
      relabelFoldedTarget π_in π_out := by
  funext ⟨a, b⟩
  rw [ModArithArchitectures.relabelFoldTarget_eq]
  rfl

/-- Concrete `Assumptions.Generative.Contexts.AdaptContext` for Transfer Learning from a frozen
pretrained Task-1 `QuadMLP` backbone (`fourierQuadMLP π_in`) to Task 2 via low-rank/sparse head
adaptation `ΔW : ZMod q → ZMod p → ℝ`. -/
def transferAdaptContext (p q : ℕ) [NeZero p] [NeZero q]
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    AdaptContext (ZMod p × ZMod p) (ZMod q) (ZMod q → ℝ)
      ((ZMod p × ZMod p → ZMod p → ℝ) × (ZMod q → ZMod p → ℝ))
      (ZMod q → ZMod p → ℝ) Unit n where
  pretrainSetting :=
    { population := uniformOn Set.univ
      task := relabelFoldedTask π_in π_out
      sampling := foldedWithoutReplacementLaw p q π_in π_out n
      model := fun θ x y => ∑ s : ZMod p, θ.2 y s * θ.1 x s
      algorithm :=
        { init := Measure.dirac ()
          step := fun _ _ _ => Measure.dirac ()
          params := fun _ => (ModArithArchitectures.quadLogits
            (ModArithArchitectures.fourierQuadMLP π_in), fun _ _ => 0) }
      loss := fun logits y => if (∀ y' : ZMod q, y' ≠ y → logits y' < logits y) then 0 else 1 }
  combine := fun θ ΔW => (θ.1, fun y s => θ.2 y s + ΔW y s)
  zeroDelta := fun _ _ => 0
  combine_zero := fun θ => by
    rcases θ with ⟨bb, W⟩
    ext <;> simp
  adaptBudget :=
    {ΔW | ∃ σ_out : Equiv.Perm (ZMod q), ΔW = ModArithArchitectures.foldModMatrix p q π_in σ_out}
  pretrainParam := (ModArithArchitectures.quadLogits
    (ModArithArchitectures.fourierQuadMLP π_in), fun _ _ => 0)
  adaptLaw := dataLaw (uniformOn Set.univ) (relabelFoldedTask π_in π_out)

/-- **Exact `AdaptContext` Zero-Error Head Transfer:**
applying `δ* = foldModMatrix p q π_in π_out ∈ ctx.adaptBudget` leaves the pretrained Task-1
`QuadMLP` backbone completely frozen and reduces downstream Task-2 `adaptEnnRisk` from `1`
(at `zeroDelta`, for `q ≥ 2`) to exact `0`. -/
theorem transfer_adaptContext_zero_risk {p q : ℕ} [NeZero p] [NeZero q] (hq2 : 2 ≤ q)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q)) (n : ℕ) :
    ModArithArchitectures.foldModMatrix p q π_in π_out ∈
        (transferAdaptContext p q π_in π_out n).adaptBudget ∧
      ((transferAdaptContext p q π_in π_out n).combine
          (transferAdaptContext p q π_in π_out n).pretrainParam
          (ModArithArchitectures.foldModMatrix p q π_in π_out)).1 =
        (transferAdaptContext p q π_in π_out n).pretrainParam.1 ∧
      (transferAdaptContext p q π_in π_out n).adaptEnnRisk
        (ModArithArchitectures.foldModMatrix p q π_in π_out) = 0 ∧
      (transferAdaptContext p q π_in π_out n).adaptEnnRisk
        (transferAdaptContext p q π_in π_out n).zeroDelta = 1 := by
  let ctx := transferAdaptContext p q π_in π_out n
  let δstar := ModArithArchitectures.foldModMatrix p q π_in π_out
  have hmem : δstar ∈ ctx.adaptBudget := ⟨π_out, rfl⟩
  have hfrozen : (ctx.combine ctx.pretrainParam δstar).1 = ctx.pretrainParam.1 := rfl
  have hhp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hrisk0 : ctx.adaptEnnRisk δstar = 0 := by
    unfold AdaptContext.adaptEnnRisk AdaptContext.adaptedModel ctx transferAdaptContext dataLaw
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod p × ZMod p,
        ∫⁻ y, ENNReal.ofReal
            (if ∀ y' : ZMod q, y' ≠ y →
                (∑ s : ZMod p, (0 + δstar y' s) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s) <
                (∑ s : ZMod p, (0 + δstar y s) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s)
              then 0 else 1)
          ∂(relabelFoldedTask π_in π_out x) = 0 := by
      intro ⟨a, b⟩
      rw [relabelFoldedTask_deterministic π_in π_out (a, b),
        lintegral_dirac' _ (measurable_of_countable _)]
      have hlogits : ∀ y : ZMod q,
          (∑ s : ZMod p, δstar y s *
            ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) (a, b) s) =
          if y = relabelFoldedTarget π_in π_out (a, b) then (p : ℝ) else 0 := by
        intro y
        have h := ModArithArchitectures.quadMLP_foldMod_exact π_in π_out a b y
        unfold ModArithArchitectures.foldModHead at h
        rw [relabelFoldTarget_eq_relabelFoldedTarget] at h
        exact h
      have harg : ∀ y' : ZMod q, y' ≠ relabelFoldedTarget π_in π_out (a, b) →
          (∑ s : ZMod p, δstar y' s *
            ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) (a, b) s) <
          (∑ s : ZMod p, δstar (relabelFoldedTarget π_in π_out (a, b)) s *
            ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) (a, b) s) := by
        intro y' hy'
        rw [hlogits y', hlogits (relabelFoldedTarget π_in π_out (a, b))]
        simp [hy', hhp_pos]
      simp only [zero_add]
      split_ifs
      exact ENNReal.ofReal_zero
    simp_rw [hinner]
    simp
  have hrisk1 : ctx.adaptEnnRisk ctx.zeroDelta = 1 := by
    unfold AdaptContext.adaptEnnRisk AdaptContext.adaptedModel ctx transferAdaptContext dataLaw
    dsimp only
    rw [Measure.lintegral_compProd (measurable_of_countable _)]
    have hinner : ∀ x : ZMod p × ZMod p,
        ∫⁻ y, ENNReal.ofReal
            (if ∀ y' : ZMod q, y' ≠ y →
                (∑ s : ZMod p, ((0 : ℝ) + 0) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s) <
                (∑ s : ZMod p, ((0 : ℝ) + 0) *
                  ModArithArchitectures.quadLogits (ModArithArchitectures.fourierQuadMLP π_in) x s)
              then 0 else 1)
          ∂(relabelFoldedTask π_in π_out x) = 1 := by
      intro x
      rw [relabelFoldedTask_deterministic π_in π_out x,
        lintegral_dirac' _ (measurable_of_countable _)]
      have hlt1 : 1 < Fintype.card (ZMod q) := by rw [ZMod.card]; omega
      obtain ⟨y', hy'⟩ := Fintype.exists_ne_of_one_lt_card hlt1 (relabelFoldedTarget π_in π_out x)
      have hnot : ¬ ∀ y₁ : ZMod q, y₁ ≠ relabelFoldedTarget π_in π_out x → (0 : ℝ) < 0 :=
        fun hall => lt_irrefl (0 : ℝ) (hall y' hy')
      simp only [add_zero, zero_mul, Finset.sum_const_zero, hnot, ↓reduceIte, ENNReal.ofReal_one]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, one_mul]
  exact ⟨hmem, hfrozen, hrisk0, hrisk1⟩

/-- **Theorem 5C (Double Separation: Gauge-Fixed Transfer Learning vs. Training Task 2 from Scratch):**
**Explicit Gauge-Fixing Requirement:** requires a gauge-fixed pretrained Stage-1 backbone supplying
exact `π_in` (Task-1 input-output equivalence alone only identifies `π_in` up to `(ZMod p)ˣ` of
order `p - 1`, leaving `(p - 1) / 2` unit scalings for Task 2's order-2 carry-seam stabilizer).

For primes `q < p` (`17 ≤ p`), `0 < δ ≤ 1`, and ANY sample size `n` in the transfer-wins window
`q² * log (q / δ) ≤ n ≤ (p / 16) * log p` (with `n ≤ p²`), Transfer Learning (`AdaptContext`)
simultaneously achieves:
1. **Factor-`p` parameter savings & rank `≤ q`** (`p * q` adapted head params vs `p² * q` flat lookup);
2. **Factor-`p! / 2` hypothesis-class compression** (`q!` vs `(p! * q!) / 2`);
3. **Sample-complexity separation:** any Transfer ERM achieves exact-recovery error `≤ δ` under
   BOTH `WithoutReplacement` and `IID`, while EVERY from-scratch estimator suffers worst-case
   exact-recovery error `≥ 1 / 4` under BOTH `WithoutReplacement` and `IID`;
4. **Exact `AdaptContext` zero-risk transfer** (`adaptEnnRisk δ* = 0` vs `adaptEnnRisk zeroDelta = 1`). -/
theorem transfer_beats_scratch_task2 {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn_le : n ≤ p * p)
    (hn_tr : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ))
    (hn_sc : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    (erm_tr : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass p q π_in)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2)
    (A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    ((ModArithArchitectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
        (ModArithArchitectures.flatLookupCost p q).params) ∧
      (Nat.card (foldedHypothesisClass p q) =
        (p.factorial / 2) * Nat.card (transferHypothesisClass p q π_in)) ∧
      (foldedWithoutReplacementLaw p q π_in π_out n
          {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (foldedIidDatasetLaw p q π_in π_out n
          {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod p),
            foldedWithoutReplacementLaw p q π_in' π_out n
              {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      (ENNReal.ofReal (1 / 4) ≤
          ⨆ π_in' : Equiv.Perm (ZMod p),
            foldedIidDatasetLaw p q π_in' π_out n
              {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      ((transferAdaptContext p q π_in π_out n).adaptEnnRisk
          (ModArithArchitectures.foldModMatrix p q π_in π_out) = 0) := by
  have hparam : (ModArithArchitectures.foldModHeadCost p q).params * (p : ℝ≥0∞) =
      (ModArithArchitectures.flatLookupCost p q).params :=
    (ModArithArchitectures.compositional_vs_flat_param_bound (by omega)
      (Nat.succ_le_of_lt (NeZero.pos q)) π_in π_out).1
  have hcard := ((transfer_task1_to_task2_hypothesis_card hqp.le π_in).2.2 hp hq hqp).1
  have htr_bounds := transfer_task1_to_task2_sample_complexity_sq hqp.le π_in π_out hδ0 hδ1 hn_tr
  have herm_sub : ∀ S : Measure (Fin n → (ZMod p × ZMod p) × ZMod q),
      S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 →
      S {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤
        S {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} := by
    intro S hfull
    have hsub : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
          erm_tr d ≠ relabelFoldedTarget π_in π_out} ⊆
        {d | ∃ f ∈ transferHypothesisClass p q π_in,
          f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} := by
      rintro d ⟨hr, hne⟩
      exact ⟨erm_tr d, herm_mem d, hne, herm_fit d hr⟩
    have hcov : {d : Fin n → (ZMod p × ZMod p) × ZMod q |
          erm_tr d ≠ relabelFoldedTarget π_in π_out} ⊆
        {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
          erm_tr d ≠ relabelFoldedTarget π_in π_out} ∪
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := by
      intro d hd
      by_cases hr : ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1
      · exact Or.inl ⟨hr, hd⟩
      · exact Or.inr hr
    calc S {d | erm_tr d ≠ relabelFoldedTarget π_in π_out}
        ≤ S ({d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm_tr d ≠ relabelFoldedTarget π_in π_out} ∪
            {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1}) := measure_mono hcov
      _ ≤ S {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm_tr d ≠ relabelFoldedTarget π_in π_out} +
            S {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} := measure_union_le _ _
      _ = S {d | (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) ∧
              erm_tr d ≠ relabelFoldedTarget π_in π_out} := by rw [hfull, add_zero]
      _ ≤ S {d | ∃ f ∈ transferHypothesisClass p q π_in,
            f ≠ relabelFoldedTarget π_in π_out ∧ ∀ i, f (d i).1 = (d i).2} := measure_mono hsub
  have hfull_wor :
      foldedWithoutReplacementLaw p q π_in π_out n
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [withoutReplacement_deterministic_eq_map (relabelFoldedTask_deterministic π_in π_out)
          (foldedWithoutReplacementLaw_withoutReplacement π_in π_out n),
        Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hfull_iid :
      foldedIidDatasetLaw p q π_in π_out n
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = 0 := by
    rw [foldedIidDatasetLaw_eq_map,
      Measure.map_apply (measurable_of_countable _) (Set.toFinite _).measurableSet]
    have hempty : (fun x : Fin n → ZMod p × ZMod p =>
          fun i => (x i, relabelFoldedTarget π_in π_out (x i))) ⁻¹'
        {d | ¬ ∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1} = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have htr_wor :
      foldedWithoutReplacementLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ :=
    (herm_sub _ hfull_wor).trans
      (htr_bounds.1 _ hn_le (foldedWithoutReplacementLaw_withoutReplacement π_in π_out n))
  have htr_iid :
      foldedIidDatasetLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ :=
    (herm_sub _ hfull_iid).trans htr_bounds.2
  have hsc_wor := folded_withoutReplacement_minimax_exact_recovery_lower_bound
    hp hq hqp hp17 π_out hn_sc
    (fun π_in' => foldedWithoutReplacementLaw p q π_in' π_out n)
    (fun π_in' => foldedWithoutReplacementLaw_withoutReplacement π_in' π_out n) A_scratch
  have hn_sc_iid : (n : ℝ) ≤ (p : ℝ) / 8 * Real.log (p : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  have hsc_iid := folded_iid_minimax_exact_recovery_lower_bound
    hp hq hqp hp17 π_out hn_sc_iid A_scratch
  have hadapt := transfer_adaptContext_zero_risk hq.two_le π_in π_out n
  exact ⟨hparam, hcard, htr_wor, htr_iid, hsc_wor, hsc_iid, hadapt.2.2.1⟩

/-- **Sample-Complexity & Minimax-Error Separation Corollary (Gauge-Fixed Pretrained Stage-1
Backbone Supplying Exact `π_in`):**
requires a gauge-fixed pretrained Stage-1 backbone supplying exact `π_in` (Task-1 input-output
equivalence alone only identifies `π_in` up to `(ZMod p)ˣ` of order `p - 1`, leaving `(p - 1) / 2`
unit scalings for Task 2's order-2 carry-seam stabilizer).

Leads directly with the statistical error separation (without `CostVector.params`) for every
`n` in `q² * log (q / δ) ≤ n ≤ (p / 16) * log p`:
1. Transfer ERM achieves exact-recovery error `≤ δ` under BOTH `WithoutReplacement` and `IID`,
2. EVERY from-scratch estimator suffers worst-case minimax error `≥ 1 / 4` under BOTH
   `WithoutReplacement` and `IID`. -/
theorem transfer_beats_scratch_sample_separation {p q n : ℕ} [NeZero p] [NeZero q]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (hp17 : 17 ≤ p)
    (π_in : Equiv.Perm (ZMod p)) (π_out : Equiv.Perm (ZMod q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn_le : n ≤ p * p)
    (hn_tr : (q : ℝ) * (q : ℝ) * Real.log ((q : ℝ) / δ) ≤ (n : ℝ))
    (hn_sc : (n : ℝ) ≤ (p : ℝ) / 16 * Real.log (p : ℝ))
    (erm_tr : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q))
    (herm_mem : ∀ d, erm_tr d ∈ transferHypothesisClass p q π_in)
    (herm_fit : ∀ d, (∀ i, (d i).2 = relabelFoldedTarget π_in π_out (d i).1) →
      ∀ i, erm_tr d (d i).1 = (d i).2)
    (A_scratch : (Fin n → (ZMod p × ZMod p) × ZMod q) → (ZMod p × ZMod p → ZMod q)) :
    (foldedWithoutReplacementLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (foldedIidDatasetLaw p q π_in π_out n
        {d | erm_tr d ≠ relabelFoldedTarget π_in π_out} ≤ ENNReal.ofReal δ) ∧
      (ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod p),
          foldedWithoutReplacementLaw p q π_in' π_out n
            {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) ∧
      (ENNReal.ofReal (1 / 4) ≤
        ⨆ π_in' : Equiv.Perm (ZMod p),
          foldedIidDatasetLaw p q π_in' π_out n
            {d | A_scratch d ≠ relabelFoldedTarget π_in' π_out}) := by
  have h := transfer_beats_scratch_task2 hp hq hqp hp17 π_in π_out hδ0 hδ1 hn_le hn_tr hn_sc
    erm_tr herm_mem herm_fit A_scratch
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Asymptotically Unbounded Sample-Complexity Separation (Gauge-Fixed Stage-1 Backbone Supplying
Exact `π_in`):**
under the gauge-fixed Stage-1 backbone setting of `transfer_beats_scratch_task2` (explicitly
requiring exact `π_in`, since Task-1 input-output equivalence alone only identifies `π_in` up to
`(ZMod p)ˣ` of order `p - 1`, leaving `(p - 1) / 2` unit scalings for Task 2's order-2 carry-seam
stabilizer), for any fixed output modulus `m ≥ 2`, any confidence `0 < δ ≤ 1`, and ANY separation
factor `M : ℝ`, eventually as `p → ∞` the from-scratch lower-bound sample threshold
`(p / 16) * log p` exceeds `M` times the `p`-independent transfer sample complexity
`m² * log (m / δ)`. -/
theorem transfer_beats_scratch_unbounded_ratio (m : ℕ) (hm : 2 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℝ) :
    ∀ᶠ p : ℕ in Filter.atTop,
      M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ)) <
        (p : ℝ) / 16 * Real.log (p : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_m_nn : 0 ≤ Real.log ((m : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      linarith))
  have hC_tend : Filter.Tendsto (fun p : ℕ => (p : ℝ) / 16) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  have hev_big : ∀ᶠ p : ℕ in Filter.atTop,
      M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ)) < (p : ℝ) / 16 :=
    hC_tend.eventually_gt_atTop _
  filter_upwards [Filter.eventually_ge_atTop 3, hev_big] with p hp3 hbig
  have hlogp_gt1 : (1 : ℝ) < Real.log (p : ℝ) := by
    have he3 : Real.exp 1 < (p : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have hp16_pos : (0 : ℝ) < (p : ℝ) / 16 := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  calc M * ((m : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / δ))
      < (p : ℝ) / 16 := hbig
    _ = (p : ℝ) / 16 * 1 := (mul_one _).symm
    _ < (p : ℝ) / 16 * Real.log (p : ℝ) := mul_lt_mul_of_pos_left hlogp_gt1 hp16_pos

end TransferAdaptation

end OpenTheory.Generative.ExpandedAssumptionsTheory
