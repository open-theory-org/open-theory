import Problems.Taxonomy
import Assumptions.Lattice
import Mathlib.Data.Finset.Card

/-! # Kernel-Checked Dominance Order, First-Class `OpenClaim`, and Pareto Frontiers

Layer 4 (`Problems.Dominance`) formalizes the assumption–conclusion preorder and frontier theory:
* `ClaimSpec S`: typed `(region, conclusion, family, signature)` specification over setup space `S`;
* `TheoremFamily S`: a `ClaimSpec S` bundled with its kernel-checked proof `Holds region conclusion`;
* **`OpenClaim S` (`S2-GAP-12`)**: first-class zero-`sorry` frontier target carrying a mandatory
  Tier-A non-vacuity witness (`nonvacuous : Witnessed region`) and NO `proved` field, with
  `resolve`, `isSubsumedBy`, `resolveOfSubsumed`, `resolveVia`, and `ofWellPosedWitness`;
* Kernel-checked dominance (`Dominates`, `StrictlyDominates`, `DomEquiv`, cross-type
  `DominatesVia`), order/proof-transfer/non-vacuity theorems (`refl`, `trans`, `implies_holds`,
  `TheoremFamily.derive`, `TheoremFamily.deriveVia`, `witnessed_left`, `inconsistent_right`,
  `domEquiv_equivalence`, `dominatesVia_id_iff`, `DominatesVia.comp`);
* Pareto frontier predicates (`IsParetoMaximal`, `ParetoFrontier`, `IsRedundantIn`),
  antichain equivalence (`paretoFrontier_antichain`), and **Finite Pareto Completeness**
  (`exists_pareto_dominating_of_finite`).
-/

open OpenTheory.Assumptions.Lattice

namespace OpenTheory.Problems

/-! ## Specifications, Proved Theorem Families, and Zero-`sorry` Open Claims -/

/-- An assumption–conclusion specification `(region, conclusion)` over setup space `S`, classified
by its `ProblemFamily` and `GuaranteeSignature` (covers both proved theorems and open targets). -/
structure ClaimSpec (S : Type*) where
  region : Set S
  conclusion : S → Prop
  family : ProblemFamily
  signature : GuaranteeSignature

/-- A kernel-proved theorem family: a `ClaimSpec S` bundled with its proof `Holds region conclusion`. -/
structure TheoremFamily (S : Type*) extends ClaimSpec S where
  proved : Holds region conclusion

/-! ## Kernel-Checked Dominance Order & Cross-Type Pullback Dominance -/

/-- **Kernel-checked dominance (`T₁ ⪰ T₂`)**: `T₁` requires weaker assumptions
(`T₂.region ⊆ T₁.region`) AND its conclusion entails `T₂`'s conclusion everywhere on `T₂.region`. -/
def Dominates {S : Type*} (T₁ T₂ : ClaimSpec S) : Prop :=
  T₂.region ⊆ T₁.region ∧ ∀ s ∈ T₂.region, T₁.conclusion s → T₂.conclusion s

/-- Strict dominance (`T₁ ≻ T₂`): `T₁` dominates `T₂` and `T₂` does not dominate `T₁`. -/
def StrictlyDominates {S : Type*} (T₁ T₂ : ClaimSpec S) : Prop :=
  Dominates T₁ T₂ ∧ ¬ Dominates T₂ T₁

/-- Mutual dominance equivalence (`T₁ ≃ T₂`). -/
def DomEquiv {S : Type*} (T₁ T₂ : ClaimSpec S) : Prop :=
  Dominates T₁ T₂ ∧ Dominates T₂ T₁

/-- **Cross-type pullback dominance** via an embedding `φ : S₂ → S₁` (e.g. a general theorem on
`BatchSetup` dominating a specialized `ModArith` or `TwoLayerNet` theorem). -/
def DominatesVia {S₁ S₂ : Type*} (φ : S₂ → S₁) (T₁ : ClaimSpec S₁) (T₂ : ClaimSpec S₂) : Prop :=
  (∀ s ∈ T₂.region, φ s ∈ T₁.region) ∧ ∀ s ∈ T₂.region, T₁.conclusion (φ s) → T₂.conclusion s

/-! ## Order, Proof-Transfer, and Non-Vacuity Theorems -/

theorem Dominates.refl {S : Type*} (T : ClaimSpec S) : Dominates T T :=
  ⟨Set.Subset.rfl, fun _ _ h => h⟩

theorem Dominates.trans {S : Type*} {T₁ T₂ T₃ : ClaimSpec S}
    (h₁₂ : Dominates T₁ T₂) (h₂₃ : Dominates T₂ T₃) : Dominates T₁ T₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun s hs h1 => h₂₃.2 s hs (h₁₂.2 s (h₂₃.1 hs) h1)⟩

theorem Dominates.implies_holds {S : Type*} {T₁ T₂ : ClaimSpec S}
    (hdom : Dominates T₁ T₂) (h₁ : Holds T₁.region T₁.conclusion) :
    Holds T₂.region T₂.conclusion :=
  fun s hs => hdom.2 s hs (h₁ s (hdom.1 hs))

/-- Automatic proof derivation from a dominating `TheoremFamily`. -/
def TheoremFamily.derive {S : Type*} (T₁ : TheoremFamily S) (T₂ : ClaimSpec S)
    (hdom : Dominates T₁.toClaimSpec T₂) : TheoremFamily S :=
  { T₂ with proved := hdom.implies_holds T₁.proved }

/-- Non-vacuity propagates upward along dominance. -/
theorem Dominates.witnessed_left {S : Type*} {T₁ T₂ : ClaimSpec S}
    (hdom : Dominates T₁ T₂) (hw : Witnessed T₂.region) : Witnessed T₁.region :=
  hw.mono hdom.1

/-- Inconsistency propagates downward along dominance. -/
theorem Dominates.inconsistent_right {S : Type*} {T₁ T₂ : ClaimSpec S}
    (hdom : Dominates T₁ T₂) (hinc : Inconsistent T₁.region) : Inconsistent T₂.region :=
  hinc.anti hdom.1

/-- Non-vacuous guarantee transfer along dominance. -/
theorem Dominates.holdsNonvacuous {S : Type*} {T₁ T₂ : ClaimSpec S}
    (hdom : Dominates T₁ T₂) (hw : Witnessed T₂.region) (h₁ : Holds T₁.region T₁.conclusion) :
    HoldsNonvacuous T₂.region T₂.conclusion :=
  ⟨hw, hdom.implies_holds h₁⟩

theorem StrictlyDominates.irrefl {S : Type*} (T : ClaimSpec S) : ¬ StrictlyDominates T T :=
  fun h => h.2 (Dominates.refl T)

theorem StrictlyDominates.asymm {S : Type*} {T₁ T₂ : ClaimSpec S}
    (h : StrictlyDominates T₁ T₂) : ¬ StrictlyDominates T₂ T₁ :=
  fun h' => h.2 h'.1

theorem StrictlyDominates.trans {S : Type*} {T₁ T₂ T₃ : ClaimSpec S}
    (h₁₂ : StrictlyDominates T₁ T₂) (h₂₃ : StrictlyDominates T₂ T₃) :
    StrictlyDominates T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun h₃₁ => h₁₂.2 (h₂₃.1.trans h₃₁)⟩

theorem StrictlyDominates.trans_dominates {S : Type*} {T₁ T₂ T₃ : ClaimSpec S}
    (h₁₂ : StrictlyDominates T₁ T₂) (h₂₃ : Dominates T₂ T₃) :
    StrictlyDominates T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃, fun h₃₁ => h₁₂.2 (h₂₃.trans h₃₁)⟩

theorem Dominates.trans_strictlyDominates {S : Type*} {T₁ T₂ T₃ : ClaimSpec S}
    (h₁₂ : Dominates T₁ T₂) (h₂₃ : StrictlyDominates T₂ T₃) :
    StrictlyDominates T₁ T₃ :=
  ⟨h₁₂.trans h₂₃.1, fun h₃₁ => h₂₃.2 (h₃₁.trans h₁₂)⟩

theorem domEquiv_equivalence (S : Type*) : Equivalence (@DomEquiv S) where
  refl T := ⟨Dominates.refl T, Dominates.refl T⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

theorem dominatesVia_id_iff {S : Type*} (T₁ T₂ : ClaimSpec S) :
    DominatesVia id T₁ T₂ ↔ Dominates T₁ T₂ :=
  Iff.rfl

theorem DominatesVia.comp {S₁ S₂ S₃ : Type*} {φ : S₂ → S₁} {ψ : S₃ → S₂}
    {T₁ : ClaimSpec S₁} {T₂ : ClaimSpec S₂} {T₃ : ClaimSpec S₃}
    (h₁₂ : DominatesVia φ T₁ T₂) (h₂₃ : DominatesVia ψ T₂ T₃) :
    DominatesVia (φ ∘ ψ) T₁ T₃ :=
  ⟨fun s hs => h₁₂.1 (ψ s) (h₂₃.1 s hs),
   fun s hs h1 => h₂₃.2 s hs (h₁₂.2 (ψ s) (h₂₃.1 s hs) h1)⟩

theorem DominatesVia.implies_holds {S₁ S₂ : Type*} {φ : S₂ → S₁}
    {T₁ : ClaimSpec S₁} {T₂ : ClaimSpec S₂}
    (hdom : DominatesVia φ T₁ T₂) (h₁ : Holds T₁.region T₁.conclusion) :
    Holds T₂.region T₂.conclusion :=
  fun s hs => hdom.2 s hs (h₁ (φ s) (hdom.1 s hs))

/-- Automatic cross-type proof derivation from a dominating `TheoremFamily`. -/
def TheoremFamily.deriveVia {S₁ S₂ : Type*} (T₁ : TheoremFamily S₁) (φ : S₂ → S₁)
    (T₂ : ClaimSpec S₂) (hdom : DominatesVia φ T₁.toClaimSpec T₂) : TheoremFamily S₂ :=
  { T₂ with proved := hdom.implies_holds T₁.proved }

/-! ## First-Class Zero-`sorry` Open Frontier Target (`S2-GAP-12`) -/

/-- **First-class zero-`sorry` Open Frontier Target (`S2-GAP-12`)**:
A formally typed conjecture in the exact same `ClaimSpec` / `Dominates` / `ParetoFrontier`
calculus as proved `TheoremFamily`s, carrying a mandatory Tier-A non-vacuity witness
(`nonvacuous : Witnessed region`) and NO `proved` field (strictly zero `sorry`). -/
structure OpenClaim (S : Type*) extends ClaimSpec S where
  id : String
  nonvacuous : Witnessed region
  description : String

namespace OpenClaim

/-- Build an `OpenClaim` on `Objects.Setup` from a `WellPosedWitnessed` region witness. -/
def ofWellPosedWitness {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace Θ] [MeasurableSpace D]
    (spec : ClaimSpec (OpenTheory.Objects.Setup X Y O Θ U T D))
    (id : String) (hwp : WellPosedWitnessed spec.region) (description : String) :
    OpenClaim (OpenTheory.Objects.Setup X Y O Θ U T D) where
  toClaimSpec := spec
  id := id
  nonvacuous := hwp.witnessed
  description := description

/-- Resolving an `OpenClaim` with a kernel-checked proof promotes it directly to a `TheoremFamily`. -/
def resolve {S : Type*} (c : OpenClaim S) (h : Holds c.region c.conclusion) :
    TheoremFamily S :=
  { c.toClaimSpec with proved := h }

/-- An `OpenClaim` is subsumed by a proved `TheoremFamily` whenever `T` dominates it. -/
def isSubsumedBy {S : Type*} (c : OpenClaim S) (T : TheoremFamily S) : Prop :=
  Dominates T.toClaimSpec c.toClaimSpec

/-- Automatically settle an `OpenClaim` subsumed by any proved `TheoremFamily`. -/
def resolveOfSubsumed {S : Type*} (c : OpenClaim S) (T : TheoremFamily S)
    (h : c.isSubsumedBy T) : TheoremFamily S :=
  T.derive c.toClaimSpec h

/-- Automatically settle an `OpenClaim` via cross-type pullback dominance `DominatesVia`. -/
def resolveVia {S₁ S₂ : Type*} (c : OpenClaim S₂) (T : TheoremFamily S₁) (φ : S₂ → S₁)
    (h : DominatesVia φ T.toClaimSpec c.toClaimSpec) : TheoremFamily S₂ :=
  T.deriveVia φ c.toClaimSpec h

/-- Any `TheoremFamily` subsuming a witnessed `OpenClaim` inherits non-vacuity of its region. -/
theorem witnessed_of_subsumed {S : Type*} {c : OpenClaim S} {T : TheoremFamily S}
    (h : c.isSubsumedBy T) : Witnessed T.region :=
  h.witnessed_left c.nonvacuous

end OpenClaim

/-! ## Pareto Frontier Predicates and Finite Completeness -/

/-- `T` is Pareto-maximal in `ℱ`: `T ∈ ℱ` and no member of `ℱ` strictly dominates `T`. -/
def IsParetoMaximal {S : Type*} (ℱ : Set (ClaimSpec S)) (T : ClaimSpec S) : Prop :=
  T ∈ ℱ ∧ ∀ T' ∈ ℱ, Dominates T' T → Dominates T T'

/-- The Pareto frontier of a family of claims/theorems `ℱ`. -/
def ParetoFrontier {S : Type*} (ℱ : Set (ClaimSpec S)) : Set (ClaimSpec S) :=
  {T | IsParetoMaximal ℱ T}

/-- `T` is redundant in `ℱ` if some member of `ℱ` strictly dominates it. -/
def IsRedundantIn {S : Type*} (ℱ : Set (ClaimSpec S)) (T : ClaimSpec S) : Prop :=
  T ∈ ℱ ∧ ∃ T' ∈ ℱ, StrictlyDominates T' T

theorem paretoFrontier_subset {S : Type*} (ℱ : Set (ClaimSpec S)) :
    ParetoFrontier ℱ ⊆ ℱ :=
  fun _ h => h.1

theorem mem_paretoFrontier_iff {S : Type*} {ℱ : Set (ClaimSpec S)} {T : ClaimSpec S} :
    T ∈ ParetoFrontier ℱ ↔ T ∈ ℱ ∧ ¬ IsRedundantIn ℱ T := by
  constructor
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, ?_⟩
    rintro ⟨-, T', hT', hdom, hnot⟩
    exact hnot (hmax T' hT' hdom)
  · rintro ⟨hT, hnotred⟩
    refine ⟨hT, fun T' hT' hdom => ?_⟩
    by_contra hnot
    exact hnotred ⟨hT, T', hT', hdom, hnot⟩

theorem paretoFrontier_antichain {S : Type*} {ℱ : Set (ClaimSpec S)}
    {T₁ T₂ : ClaimSpec S} (h₁ : T₁ ∈ ParetoFrontier ℱ) (h₂ : T₂ ∈ ParetoFrontier ℱ)
    (hdom : Dominates T₁ T₂) : DomEquiv T₁ T₂ :=
  ⟨hdom, h₂.2 T₁ h₁.1 hdom⟩

/-- **Finite Pareto Completeness**: every claim in a finite registry `ℱ` is dominated by some
member of `ParetoFrontier ℱ` (proved by strong induction on strict dominator count). -/
theorem exists_pareto_dominating_of_finite {S : Type*} (ℱ : Finset (ClaimSpec S))
    {T : ClaimSpec S} (hT : T ∈ ℱ) :
    ∃ Tstar ∈ ParetoFrontier (ℱ : Set (ClaimSpec S)), Dominates Tstar T := by
  classical
  let strictDoms : ClaimSpec S → Finset (ClaimSpec S) :=
    fun X => ℱ.filter fun Y => StrictlyDominates Y X
  have hstrong : ∀ n : ℕ, ∀ X ∈ ℱ, (strictDoms X).card ≤ n →
      ∃ Tstar ∈ ParetoFrontier (ℱ : Set (ClaimSpec S)), Dominates Tstar X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X hX hcard
      by_cases hne : (strictDoms X).Nonempty
      · obtain ⟨Y, hYmem⟩ := hne
        have hY_in : Y ∈ ℱ := (Finset.mem_filter.mp hYmem).1
        have hY_sdom : StrictlyDominates Y X := (Finset.mem_filter.mp hYmem).2
        have hssub : strictDoms Y ⊂ strictDoms X := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun Z hZ => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hZ ⊢
            exact ⟨hZ.1, hZ.2.trans hY_sdom⟩
          · have hYY : Y ∈ strictDoms Y := heq ▸ hYmem
            exact StrictlyDominates.irrefl Y (Finset.mem_filter.mp hYY).2
        have hlt : (strictDoms Y).card < n :=
          lt_of_lt_of_le (Finset.card_lt_card hssub) hcard
        obtain ⟨Tstar, hTstar_pf, hTstar_dom⟩ := ih (strictDoms Y).card hlt Y hY_in le_rfl
        exact ⟨Tstar, hTstar_pf, hTstar_dom.trans hY_sdom.1⟩
      · refine ⟨X, ?_, Dominates.refl X⟩
        rw [mem_paretoFrontier_iff]
        refine ⟨hX, ?_⟩
        rintro ⟨-, Y, hY, hsdom⟩
        exact hne ⟨Y, Finset.mem_filter.mpr ⟨hY, hsdom⟩⟩
  exact hstrong (strictDoms T).card T hT le_rfl

end OpenTheory.Problems
