import Theorems.Bridge.Tester
import Theorems.Bridge.Testers.Linearity
import Theorems.Bridge.Testers.LinearityZMod
import Theorems.Bridge.Testers.Junta
import Theorems.Bridge.Testers.Invariance
import Theorems.Bridge.Testers.Lipschitz
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Bridge Tester Instances: Linearity, Juntas, Finite-Group Additivity, and Coordinate Symmetry

Layer 5 (`Theorems.Bridge.Testers.Instances`) plugs all general combinatorial local-to-global
theorems into the unified tester interface (`Theorems.Bridge.Tester`, `Problems.LocalToGlobalCert`,
`Problems.BlackBoxTesterCert`, `Problems.TheoremFamily`, and `Problems.Dominates`):

1. **BLR Linearity over `𝔽₂`** (`linearity_localToGlobal`, `locate_linearity`,
   `linearityLocalToGlobalCert`, `linearityTesterCert`, `linearity_isBlackBoxTestable`);
2. **Juntas on the Boolean hypercube** (`flipCheck`, `junta_localToGlobal`, `junta_card_localToGlobal`,
   `locate_junta`, `juntaLocalToGlobalCert`, `juntaTesterCert`, `junta_isBlackBoxTestable`);
3. **Finite abelian group additivity** (`rej_linearityCheck_eq_zmod`, `localToGlobal_zmod_of_lt`,
   `locate_zmod` calling unified `Bridge.locate_below` with ZERO duplication of `locate_of_lt`,
   `zmodAdditivityTesterCert`, `zmodAdditivity_isBlackBoxTestable` — task-specific modular addition
   belongs cleanly in `Theorems/Instances/ModArith/Bridge/`);
4. **Coordinate symmetry under permutations** (`symmetricSet`, `smulInvariantMeasure_domMulAct_perm_pi`,
   `smulInvariantMeasure_domMulAct_perm_uniformOn`, `symmetry_distToSet_le_rej`,
   `symmetry_localToGlobal`, `locate_symmetry`, `locate_symmetry_pi`,
   `symmetry_localToGlobal_uniformOn`, `locate_symmetry_uniformOn`, `symmetryLocalToGlobalCert`,
   `symmetryTesterCert`, `symmetry_isBlackBoxTestable`);
5. **`TheoremFamily` Exports & Intra-Bridge Dominance**: `juntaLocate_dominates_juntaCardLocate`
   proving in Lean's kernel that the tight `|Jᶜ| / 2` junta bridge dominates the `J`-independent
   `|ι| / 2` junta bridge under `Problems.Dominates`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Metrics OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World OpenTheory.Problems
open OpenTheory.Theorems.Bridge
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Bridge.Testers

/-- Two filters by equivalent predicates agree, whatever their decidability instances. -/
private theorem filter_congr_inst {α : Type*} (s : Finset α) {p q : α → Prop}
    {_ : DecidablePred p} {_ : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    s.filter p = s.filter q := by
  ext x
  simp [h x]

/-! ## 1. BLR Linearity Over `𝔽₂` -/

section LinearityInstance

variable {V : Type*} [AddCommGroup V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **BLR as local-to-global**: over a finite abelian group of exponent `2`, with uniform
population and uniform query pairs, linearity has local-to-global constant `1`. -/
theorem linearity_localToGlobal (hV : ∀ x : V, x + x = 0) :
    LocalToGlobal (uniformOn (Set.univ : Set V)) (uniformOn (Set.univ : Set (V × V)))
      linearityCheck {g : V → ZMod 2 | Task.IsAddHom g} 1 := by
  classical
  have h := localToGlobal_of_counting (A := V) (B := ZMod 2) (Ω := V × V)
    (check := linearityCheck) (R := {g | Task.IsAddHom g}) (c := 1) zero_le_one fun f => by
      obtain ⟨g, hg, hdist⟩ := Linearity.blr hV f
      refine ⟨g, hg, (le_of_eq ?_).trans (hdist.trans (le_of_eq ?_))⟩
      · rw [Linearity.dist, filter_congr_inst univ fun _ => Iff.rfl]
      · rw [Linearity.rej, one_mul, Fintype.card_prod, Nat.cast_mul, sq]
        exact congrArg (fun A : Finset (V × V) =>
          (#A : ℝ) / ((Fintype.card V : ℝ) * Fintype.card V))
          (filter_congr_inst univ fun _ => Iff.rfl)
  simpa using h

/-- **The bridge theorem for BLR linearity.** -/
theorem locate_linearity (hV : ∀ x : V, x + x = 0) (f : V → ZMod 2) {τ t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (V × V))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set V)) f {g | Task.IsAddHom g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  simpa using locate (Q := uniformOn (Set.univ : Set (V × V))) (τ := τ)
    (linearity_localToGlobal hV) (f := f) (Set.toFinite _).measurableSet ht m

/-- `Problems.LocalToGlobalCert` for BLR linearity over `𝔽₂`. -/
def linearityLocalToGlobalCert (hV : ∀ x : V, x + x = 0) :
    LocalToGlobalCert (V → ZMod 2) {g | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set V)) f {g | Task.IsAddHom g} ≤ ε}) :=
  (linearity_localToGlobal hV).toLocalToGlobalCert
    (fun _ hf => rej_eq_zero_of_forall (linearityCheck_of_isAddHom hf))

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for BLR linearity over `𝔽₂`. -/
def linearityTesterCert (hV : ∀ x : V, x + x = 0) (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert (V → ZMod 2) (Fin m₀ → (V × V) × Bool)
      {g | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set V)) f {g | Task.IsAddHom g} ≤ ε}) :=
  localCheckTesterCert (linearity_localToGlobal hV)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (linearityCheck_of_isAddHom hf))
    m₀ τ₀ hτ₀

/-- BLR linearity over `𝔽₂` is `Problems.IsBlackBoxTestable` at `AccessModel.queries`. -/
theorem linearity_isBlackBoxTestable {V : Type} [AddCommGroup V] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (hV : ∀ x : V, x + x = 0) (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries {g : V → ZMod 2 | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set V)) f {g | Task.IsAddHom g} ≤ ε}) :=
  ⟨Fin m₀ → (V × V) × Bool, inferInstance, linearityTesterCert hV m₀ τ₀ hτ₀, le_rfl⟩

end LinearityInstance

/-! ## 2. Juntas on the Boolean Hypercube -/

section JuntaInstance

open scoped Classical

/-- **Junta flip check**: flipping a coordinate `i ∉ J` does not change `f`. -/
def flipCheck {ι B : Type*} (J : Finset ι) (f : (ι → ZMod 2) → B)
    (q : (ι → ZMod 2) × {i : ι // i ∉ J}) : Prop :=
  f (Junta.flipAt q.2.1 q.1) = f q.1

/-- Completeness of `flipCheck`: every junta on `J` passes every flip query. -/
theorem flipCheck_of_junta {ι B : Type*} {J : Finset ι} {f : (ι → ZMod 2) → B}
    (hf : Task.Junta J f) (q : (ι → ZMod 2) × {i : ι // i ∉ J}) : flipCheck J f q :=
  hf _ _ fun j hj => by
    have hne : j ≠ q.2.1 := fun h => q.2.2 (h ▸ hj)
    simp [Junta.flipAt, Function.update_of_ne hne]

variable {ι B : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Under the uniform query law on `(ι → ZMod 2) × {i // i ∉ J}`, the violation rate of
`flipCheck J` equals `Junta.flipRej J`. -/
theorem rej_flipCheck (J : Finset ι) (f : (ι → ZMod 2) → B) :
    rej (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J}))) (flipCheck J) f =
      ENNReal.ofReal (Junta.flipRej J f) := by
  rw [rej_uniformOn, Junta.flipRej]
  congr 1
  have hcard_sub : Fintype.card {i : ι // i ∉ J} = Jᶜ.card := by
    rw [Fintype.card_subtype_compl, Finset.card_compl, Fintype.card_coe]
  have hcard_num :
      #(univ.filter fun q : (ι → ZMod 2) × {i : ι // i ∉ J} => ¬ flipCheck J f q) =
        ((univ ×ˢ Jᶜ).filter fun p : (ι → ZMod 2) × ι =>
          f (Junta.flipAt p.2 p.1) ≠ f p.1).card := by
    refine Finset.card_bij (fun q _ => (q.1, q.2.1)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr q.2.2⟩, hq.2⟩
    · intro q₁ _ q₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (Subtype.ext h2)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      refine ⟨(p.1, ⟨p.2, hp.1.2⟩), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
  rw [hcard_num, Fintype.card_prod, hcard_sub, Nat.cast_mul]

/-- **Junta local-to-global** with tight constant `|Jᶜ| / 2`. -/
theorem junta_localToGlobal (J : Finset ι) :
    LocalToGlobal (uniformOn (Set.univ : Set (ι → ZMod 2)))
      (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J})))
      (flipCheck J) {g : (ι → ZMod 2) → B | Task.Junta J g}
      (ENNReal.ofReal ((Jᶜ.card : ℝ) / 2)) := by
  intro f
  obtain ⟨g, hg, hdist⟩ := Junta.exists_junta_dist_le J f
  refine (distToSet_le hg).trans ?_
  rw [taskDist_uniformOn, rej_flipCheck, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Junta.dist, filter_congr_inst univ fun _ => Iff.rfl] using hdist

/-- `J`-independent junta local-to-global with constant `|ι| / 2`. -/
theorem junta_card_localToGlobal (J : Finset ι) :
    LocalToGlobal (uniformOn (Set.univ : Set (ι → ZMod 2)))
      (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J})))
      (flipCheck J) {g : (ι → ZMod 2) → B | Task.Junta J g}
      (ENNReal.ofReal ((Fintype.card ι : ℝ) / 2)) := by
  refine (junta_localToGlobal J).mono_const (ENNReal.ofReal_le_ofReal ?_)
  have : (Jᶜ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  linarith

/-- **The bridge theorem for juntas.** -/
theorem locate_junta {J : Finset ι} (hJ : Jᶜ.Nonempty) (f : (ι → ZMod 2) → B) {τ t : ℝ}
    (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J}))) m
        {qs | Accepts (flipCheck J) f τ qs ∧
          ENNReal.ofReal ((Jᶜ.card : ℝ) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ι → ZMod 2))) f {g | Task.Junta J g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have : Nonempty {i : ι // i ∉ J} := by
    obtain ⟨i, hi⟩ := hJ
    exact ⟨⟨i, by simpa using hi⟩⟩
  exact locate (Q := uniformOn (Set.univ : Set ((ι → ZMod 2) × {i : ι // i ∉ J}))) (τ := τ)
    (junta_localToGlobal J) (f := f) (Set.toFinite _).measurableSet ht m

/-- `Problems.LocalToGlobalCert` for juntas on the Boolean hypercube. -/
def juntaLocalToGlobalCert {J : Finset ι} (hJ : Jᶜ.Nonempty) :
    LocalToGlobalCert ((ι → ZMod 2) → B) {g | Task.Junta J g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ι → ZMod 2))) f {g | Task.Junta J g} ≤ ε}) :=
  have : Nonempty {i : ι // i ∉ J} := let ⟨i, hi⟩ := hJ; ⟨⟨i, by simpa using hi⟩⟩
  (junta_localToGlobal (B := B) J).toLocalToGlobalCert
    (fun _ hf => rej_eq_zero_of_forall (flipCheck_of_junta hf))

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for juntas on the Boolean hypercube. -/
def juntaTesterCert {J : Finset ι} (hJ : Jᶜ.Nonempty) (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert ((ι → ZMod 2) → B) (Fin m₀ → ((ι → ZMod 2) × {i : ι // i ∉ J}) × Bool)
      {g | Task.Junta J g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ι → ZMod 2))) f {g | Task.Junta J g} ≤ ε}) :=
  have : Nonempty {i : ι // i ∉ J} := let ⟨i, hi⟩ := hJ; ⟨⟨i, by simpa using hi⟩⟩
  localCheckTesterCert (junta_localToGlobal (B := B) J)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (flipCheck_of_junta hf))
    m₀ τ₀ hτ₀

/-- Juntas on the Boolean hypercube are `Problems.IsBlackBoxTestable` at `AccessModel.queries`. -/
theorem junta_isBlackBoxTestable {ι : Type} {B : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {J : Finset ι} (hJ : Jᶜ.Nonempty)
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries {g : (ι → ZMod 2) → B | Task.Junta J g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ι → ZMod 2))) f {g | Task.Junta J g} ≤ ε}) :=
  ⟨Fin m₀ → ((ι → ZMod 2) × {i : ι // i ∉ J}) × Bool, inferInstance,
    juntaTesterCert (B := B) hJ m₀ τ₀ hτ₀, le_rfl⟩

end JuntaInstance

/-! ## 3. Finite Abelian Group Additivity (Deduplicated via `Bridge.locate_below`) -/

section ZModAdditivity

private theorem zmodConst_nonneg : 0 ≤ (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ≤ 3 := by
    calc Real.sqrt 5 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

variable {G A : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [AddCommGroup A]

/-- Under the uniform query law on `G × G`, the violation rate of `linearityCheck` equals
`LinearityZMod.rej`. -/
theorem rej_linearityCheck_eq_zmod (f : G → A) :
    rej (uniformOn (Set.univ : Set (G × G))) linearityCheck f =
      ENNReal.ofReal (LinearityZMod.rej f) := by
  classical
  rw [rej_uniformOn, LinearityZMod.rej]
  congr 1
  rw [Fintype.card_prod, Nat.cast_mul, ← sq]
  exact congrArg (fun S : Finset (G × G) => (#S : ℝ) / (Fintype.card G : ℝ) ^ 2)
    (filter_congr_inst univ fun _ => Iff.rfl)

/-- **Thresholded local-to-global for finite abelian group additivity** (`rej < 1 / 6`). -/
theorem localToGlobal_zmod_of_lt (f : G → A)
    (h : rej (uniformOn (Set.univ : Set (G × G))) linearityCheck f < ENNReal.ofReal (1 / 6)) :
    distToSet (uniformOn (Set.univ : Set G)) f {g : G → A | Task.IsAddHom g} ≤
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2) *
        rej (uniformOn (Set.univ : Set (G × G))) linearityCheck f := by
  classical
  rw [rej_linearityCheck_eq_zmod] at h ⊢
  have hlt : LinearityZMod.rej f < 1 / 6 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 6)).mp h
  obtain ⟨g, hg, -, hdist⟩ := LinearityZMod.blr f hlt
  refine (distToSet_le (g := ⇑g) hg).trans ?_
  rw [taskDist_uniformOn, ← ENNReal.ofReal_mul zmodConst_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [LinearityZMod.dist] at hdist
  exact (le_of_eq (congrArg (fun S : Finset G => (#S : ℝ) / Fintype.card G)
    (filter_congr_inst univ fun _ => Iff.rfl))).trans hdist

/-- **The bridge theorem for finite-group additivity** (calling unified `Bridge.locate_below`
directly — zero duplicate `locate_of_lt`). -/
theorem locate_zmod (f : G → A) {τ t : ℝ} (ht : 0 ≤ t) (hθ : τ + t ≤ 1 / 6) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set (G × G))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set G)) f {g : G → A | Task.IsAddHom g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_below (Q := uniformOn (Set.univ : Set (G × G))) (τ := τ)
    (localToGlobal_zmod_of_lt f) (ENNReal.ofReal_le_ofReal hθ)
    (Set.toFinite _).measurableSet ht m

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for finite abelian group additivity
(via `localCheckThresholdTesterCert` at threshold `θ = 1 / 6`). -/
def zmodAdditivityTesterCert (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ 1 / 6) :
    BlackBoxTesterCert (G → A) (Fin m₀ → (G × G) × Bool)
      {g : G → A | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set G)) f {g : G → A | Task.IsAddHom g} ≤ ε}) :=
  localCheckThresholdTesterCert (localToGlobal_zmod_of_lt (G := G) (A := A))
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (linearityCheck_of_isAddHom hf))
    m₀ τ₀ hτ₀ hτθ

/-- Finite abelian group additivity is `Problems.IsBlackBoxTestable` at `AccessModel.queries`. -/
theorem zmodAdditivity_isBlackBoxTestable {G : Type} {A : Type*}
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup A]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ 1 / 6) :
    IsBlackBoxTestable .queries {g : G → A | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set G)) f {g : G → A | Task.IsAddHom g} ≤ ε}) :=
  ⟨Fin m₀ → (G × G) × Bool, inferInstance,
    zmodAdditivityTesterCert (G := G) (A := A) m₀ τ₀ hτ₀ hτθ, le_rfl⟩

end ZModAdditivity

/-! ## 4. Coordinate Symmetry Under Permutations -/

section SymmetryInstance

variable {ι R Y : Type*} [Fintype ι] [MeasurableSpace R]

/-- The target set of permutation-symmetric functions `(ι → R) → Y`. -/
def symmetricSet (ι R Y : Type*) : Set ((ι → R) → Y) :=
  {h | Task.Invariant (fun (σ : Equiv.Perm ι) (x : ι → R) => x ∘ σ) h}

/-- The domain permutation action of `(Equiv.Perm ι)ᵈᵐᵃ` on `ι → R` is measurable. -/
instance instMeasurableConstSMulDomMulActPerm :
    MeasurableConstSMul (Equiv.Perm ι)ᵈᵐᵃ (ι → R) where
  measurable_const_smul g :=
    Measurable.of_eval fun i => measurable_pi_apply (DomMulAct.mk.symm g i)

/-- Every IID product measure `Measure.pi (fun _ => μ)` on `ι → R` is invariant under coordinate
permutations (`DomMulAct (Equiv.Perm ι)`). -/
theorem smulInvariantMeasure_domMulAct_perm_pi (μ : Measure R) [SigmaFinite μ] :
    SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) (Measure.pi fun _ : ι => μ) := by
  refine ⟨fun g s hs => ?_⟩
  let e : Equiv.Perm ι := (DomMulAct.mk.symm g).symm
  have hmp := measurePreserving_piCongrLeft (α := fun _ : ι => R) (fun _ : ι => μ) e
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ι => R) e : (ι → R) → (ι → R)) =
      fun x => g • x := by
    funext x i
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => R) x (e.symm i)
    rw [e.apply_symm_apply] at h1
    exact h1
  rw [← hfun]
  exact hmp.measure_preimage hs.nullMeasurableSet

/-- The uniform law on a finite product `ι → R` is invariant under coordinate permutations. -/
theorem smulInvariantMeasure_domMulAct_perm_uniformOn [Fintype R] [MeasurableSingletonClass R] :
    SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) (uniformOn (Set.univ : Set (ι → R))) := by
  classical
  refine ⟨fun g s _ => ?_⟩
  let e : (ι → R) ≃ (ι → R) := MulAction.toPerm g
  have hpre : ((g • ·) ⁻¹' s : Set (ι → R)) = e ⁻¹' s := rfl
  rw [hpre, uniformOn_univ, uniformOn_univ]
  congr 1
  set s₁ : Finset (ι → R) := (e ⁻¹' s).toFinite.toFinset
  set s₂ : Finset (ι → R) := s.toFinite.toFinset
  have h1 : s₁.card = s₂.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simpa [s₁, s₂] using hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [s₁, s₂] using hy
  rw [show e ⁻¹' s = (s₁ : Set (ι → R)) from (Set.Finite.coe_toFinset _).symm,
    show s = (s₂ : Set (ι → R)) from (Set.Finite.coe_toFinset _).symm,
    Measure.count_apply_finset, Measure.count_apply_finset, h1]

omit [Fintype ι] [MeasurableSpace R] in
private theorem symmetricSet_eq_invariantSet :
    symmetricSet ι R Y = Invariance.invariantSet (X := ι → R) (Y := Y) (Equiv.Perm ι)ᵈᵐᵃ := by
  ext h
  simp only [symmetricSet, Invariance.invariantSet, Set.mem_ofPred_eq, Task.Invariant]
  constructor
  · intro hh g x
    exact hh (DomMulAct.mk.symm g) x
  · intro hh σ x
    exact hh (DomMulAct.mk σ) x

private theorem rej_symmetryCheck_eq [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    [MeasurableSpace (Equiv.Perm ι)ᵈᵐᵃ] [MeasurableSingletonClass (Equiv.Perm ι)ᵈᵐᵃ]
    (P : Measure (ι → R)) {f : (ι → R) → Y} (hf : Measurable f) :
    rej (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) symmetryCheck f =
      rej (Invariance.queryLaw (G := (Equiv.Perm ι)ᵈᵐᵃ) P)
        (invarianceCheck fun (g : (Equiv.Perm ι)ᵈᵐᵃ) (x : ι → R) => g • x) f := by
  classical
  let _ : Fintype (Equiv.Perm ι)ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm ι) DomMulAct.mk
  have hS : MeasurableSet {q : (ι → R) × Equiv.Perm ι | ¬ symmetryCheck f q} := by
    refine MeasurableSet.compl ?_
    exact measurableSet_eq_fun
      (measurable_from_prod_countable_left fun σ =>
        hf.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i)))
      (hf.comp measurable_fst)
  rw [Invariance.rej_eq_lintegral P hf, rej, Measure.prod_apply hS]
  refine lintegral_congr fun x => ?_
  have hset : Prod.mk x ⁻¹' {q : (ι → R) × Equiv.Perm ι | ¬ symmetryCheck f q} =
      {σ : Equiv.Perm ι | f (x ∘ σ) ≠ f x} := rfl
  rw [hset, Invariance.uniformOn_univ_eq]
  have hcard_f :
      #(univ.filter fun σ : Equiv.Perm ι => f (x ∘ σ) ≠ f x) =
        #(univ.filter fun g : (Equiv.Perm ι)ᵈᵐᵃ => f (g • x) ≠ f x) := by
    refine Finset.card_bij (fun σ _ => DomMulAct.mk σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, hσ.2⟩
    · intro σ₁ _ σ₂ _ h
      exact DomMulAct.mk.injective h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨DomMulAct.mk.symm g, ?_, DomMulAct.mk.apply_symm_apply g⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hg.2⟩
  have hcard_g : Fintype.card (Equiv.Perm ι) = Fintype.card (Equiv.Perm ι)ᵈᵐᵃ :=
    Fintype.card_congr DomMulAct.mk
  rw [hcard_f, hcard_g]

/-- **Local-to-global for coordinate symmetry, constant `1`.** -/
theorem symmetry_distToSet_le_rej [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (P : Measure (ι → R)) [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P]
    {f : (ι → R) → Y} (hf : Measurable f) :
    distToSet P f (symmetricSet ι R Y) ≤
      rej (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) symmetryCheck f := by
  classical
  let _ : MeasurableSpace (Equiv.Perm ι)ᵈᵐᵃ := ⊤
  have : MeasurableSingletonClass (Equiv.Perm ι)ᵈᵐᵃ := ⟨fun _ => trivial⟩
  let _ : Fintype (Equiv.Perm ι)ᵈᵐᵃ := Fintype.ofEquiv (Equiv.Perm ι) DomMulAct.mk
  rw [symmetricSet_eq_invariantSet, rej_symmetryCheck_eq P hf]
  exact Invariance.distToSet_le_rej (G := (Equiv.Perm ι)ᵈᵐᵃ) P hf

/-- `LocalToGlobal` for coordinate symmetry, constant `1`, on discrete spaces. -/
theorem symmetry_localToGlobal [DiscreteMeasurableSpace (ι → R)]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (P : Measure (ι → R)) [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P] :
    LocalToGlobal P (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι))))
      symmetryCheck (symmetricSet ι R Y) 1 :=
  fun _ => by
    rw [one_mul]
    exact symmetry_distToSet_le_rej P Measurable.of_discrete

/-- **The bridge theorem for coordinate symmetry.** -/
theorem locate_symmetry [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (P : Measure (ι → R)) [IsProbabilityMeasure P]
    [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → R) P]
    {f : (ι → R) → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw (P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) m
        {qs | Accepts symmetryCheck f τ qs ∧
          ENNReal.ofReal (τ + t) < distToSet P f (symmetricSet ι R Y)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have hS : MeasurableSet {q : (ι → R) × Equiv.Perm ι | ¬ symmetryCheck f q} := by
    refine MeasurableSet.compl ?_
    exact measurableSet_eq_fun
      (measurable_from_prod_countable_left fun σ =>
        hf.comp (Measurable.of_eval fun i => measurable_pi_apply (σ i)))
      (hf.comp measurable_fst)
  have h := locate_of_le (Q := P.prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) (τ := τ)
    (c := 1) (by rw [one_mul]; exact symmetry_distToSet_le_rej P hf) hS ht m
  simp only [one_mul] at h
  exact h

/-- Specialization of `locate_symmetry` to IID product populations `Measure.pi (fun _ => μ)`. -/
theorem locate_symmetry_pi [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (μ : Measure R) [IsProbabilityMeasure μ]
    {f : (ι → R) → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw ((Measure.pi fun _ : ι => μ).prod (uniformOn (Set.univ : Set (Equiv.Perm ι)))) m
        {qs | Accepts symmetryCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            distToSet (Measure.pi fun _ : ι => μ) f (symmetricSet ι R Y)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have := smulInvariantMeasure_domMulAct_perm_pi (ι := ι) μ
  exact locate_symmetry (Measure.pi fun _ : ι => μ) hf ht m

/-- `LocalToGlobal` for coordinate symmetry under the uniform population on finite `ι → R`. -/
theorem symmetry_localToGlobal_uniformOn [Fintype R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)] :
    LocalToGlobal (uniformOn (Set.univ : Set (ι → R)))
      ((uniformOn (Set.univ : Set (ι → R))).prod (uniformOn (Set.univ : Set (Equiv.Perm ι))))
      symmetryCheck (symmetricSet ι R Y) 1 := by
  have := smulInvariantMeasure_domMulAct_perm_uniformOn (ι := ι) (R := R)
  intro f
  rw [one_mul]
  exact symmetry_distToSet_le_rej (uniformOn (Set.univ : Set (ι → R))) (measurable_of_countable f)

/-- Specialization of `locate_symmetry` to the uniform population on finite `ι → R`. -/
theorem locate_symmetry_uniformOn [Fintype R] [Nonempty R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (f : (ι → R) → Y) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    sampleLaw ((uniformOn (Set.univ : Set (ι → R))).prod
        (uniformOn (Set.univ : Set (Equiv.Perm ι)))) m
        {qs | Accepts symmetryCheck f τ qs ∧
          ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ι → R))) f (symmetricSet ι R Y)} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := by
  have := smulInvariantMeasure_domMulAct_perm_uniformOn (ι := ι) (R := R)
  exact locate_symmetry (uniformOn (Set.univ : Set (ι → R))) (measurable_of_countable f) ht m

/-- `Problems.LocalToGlobalCert` for coordinate symmetry under uniform laws on finite `ι → R`. -/
def symmetryLocalToGlobalCert [Fintype R] [Nonempty R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)] :
    LocalToGlobalCert ((ι → R) → Y) (symmetricSet ι R Y)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ι → R))) f (symmetricSet ι R Y) ≤ ε}) :=
  (symmetry_localToGlobal_uniformOn (ι := ι) (R := R) (Y := Y)).toLocalToGlobalCert
    (fun _ hf => rej_eq_zero_of_forall (symmetryCheck_of_invariant hf))

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for coordinate symmetry on finite
`ι → R`. -/
def symmetryTesterCert [Fintype R] [Nonempty R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert ((ι → R) → Y) (Fin m₀ → ((ι → R) × Equiv.Perm ι) × Bool)
      (symmetricSet ι R Y)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ι → R))) f (symmetricSet ι R Y) ≤ ε}) :=
  localCheckTesterCert (symmetry_localToGlobal_uniformOn (ι := ι) (R := R) (Y := Y))
    (fun f => (measurableSet_eq_fun
      (measurable_from_prod_countable_left fun σ =>
        (measurable_of_countable f).comp (Measurable.of_eval fun i => measurable_pi_apply (σ i)))
      ((measurable_of_countable f).comp measurable_fst)).compl)
    (fun _ hf => rej_eq_zero_of_forall (symmetryCheck_of_invariant hf))
    m₀ τ₀ hτ₀

/-- Coordinate symmetry on finite `ι → R` is `Problems.IsBlackBoxTestable` at
`AccessModel.queries`. -/
theorem symmetry_isBlackBoxTestable {ι R : Type} {Y : Type*}
    [Fintype ι] [MeasurableSpace R] [Fintype R] [Nonempty R] [MeasurableSingletonClass R]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]
    (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries (symmetricSet ι R Y)
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ι → R))) f (symmetricSet ι R Y) ≤ ε}) :=
  ⟨Fin m₀ → ((ι → R) × Equiv.Perm ι) × Bool, inferInstance,
    symmetryTesterCert (ι := ι) (R := R) (Y := Y) m₀ τ₀ hτ₀, le_rfl⟩

end SymmetryInstance

/-! ## 5. `TheoremFamily` Exports & Intra-Bridge Dominance -/

section InstanceTheoremFamilies

open scoped Classical

/-- `TheoremFamily` for tight `|Jᶜ| / 2` junta localization on `Objects.Setup`. -/
def juntaLocate_theoremFamily {ι B O Θ U T D : Type*} [Zero T]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    {J : Finset ι} (hJ : Jᶜ.Nonempty) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup (ι → ZMod 2) B O Θ U T D) :=
  have : Nonempty {i : ι // i ∉ J} := let ⟨i, hi⟩ := hJ; ⟨⟨i, by simpa using hi⟩⟩
  locateNear_theoremFamily (flipCheck J) {g : (ι → ZMod 2) → B | Task.Junta J g}
    (ENNReal.ofReal ((Jᶜ.card : ℝ) / 2)) (junta_localToGlobal J)
    (fun _ => (Set.toFinite _).measurableSet) τ t ht m

/-- `TheoremFamily` for `J`-independent `|ι| / 2` junta localization on `Objects.Setup`. -/
def juntaCardLocate_theoremFamily {ι B O Θ U T D : Type*} [Zero T]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    {J : Finset ι} (hJ : Jᶜ.Nonempty) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup (ι → ZMod 2) B O Θ U T D) :=
  have : Nonempty {i : ι // i ∉ J} := let ⟨i, hi⟩ := hJ; ⟨⟨i, by simpa using hi⟩⟩
  locateNear_theoremFamily (flipCheck J) {g : (ι → ZMod 2) → B | Task.Junta J g}
    (ENNReal.ofReal ((Fintype.card ι : ℝ) / 2)) (junta_card_localToGlobal J)
    (fun _ => (Set.toFinite _).measurableSet) τ t ht m

/-- **Kernel-checked Intra-Bridge Dominance**: on identical setup regions, the tight `|Jᶜ| / 2`
junta localization theorem dominates the `J`-independent `|ι| / 2` junta theorem via
`Problems.Dominates` (tighter `NearDetTask` radius yields smaller failure-event probability). -/
theorem juntaLocate_dominates_juntaCardLocate {ι B O Θ U T D : Type*} [Zero T]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    {J : Finset ι} (hJ : Jᶜ.Nonempty) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    Dominates
      (juntaLocate_theoremFamily (B := B) (O := O) (Θ := Θ) (U := U) (T := T) (D := D)
        hJ τ t ht m).toClaimSpec
      (juntaCardLocate_theoremFamily (B := B) (O := O) (Θ := Θ) (U := U) (T := T) (D := D)
        hJ τ t ht m).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ h1 f hf => ?_⟩
  have hle : ENNReal.ofReal ((Jᶜ.card : ℝ) / 2) * ENNReal.ofReal (τ + t) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / 2) * ENNReal.ofReal (τ + t) := by
    have hcard : (Jᶜ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
    gcongr
  have hsub_region :
      (NearDetTask (ENNReal.ofReal ((Jᶜ.card : ℝ) / 2) * ENNReal.ofReal (τ + t))
          {g : (ι → ZMod 2) → B | Task.Junta J g} : Region (ι → ZMod 2) B O Θ U T D) ⊆
        NearDetTask (ENNReal.ofReal ((Fintype.card ι : ℝ) / 2) * ENNReal.ofReal (τ + t))
          {g : (ι → ZMod 2) → B | Task.Junta J g} :=
    NearDetTask.mono hle
  refine (measure_mono ?_).trans (h1 f hf)
  rintro qs ⟨hacc, hnot⟩
  exact ⟨hacc, fun hmem => hnot (hsub_region hmem)⟩

/-- `TheoremFamily` for BLR linearity localization on `Objects.Setup`. -/
def linearityLocate_theoremFamily {V O Θ U T D : Type*} [Zero T]
    [AddCommGroup V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace U] [MeasurableSpace D]
    (hV : ∀ x : V, x + x = 0) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup V (ZMod 2) O Θ U T D) :=
  locateNear_theoremFamily linearityCheck {g : V → ZMod 2 | Task.IsAddHom g} 1
    (linearity_localToGlobal hV) (fun _ => (Set.toFinite _).measurableSet) τ t ht m

/-- `TheoremFamily` for finite pseudometric Lipschitz localization on `Objects.Setup`. -/
def lipschitzLocate_theoremFamily {X O Θ U T D : Type*} [Zero T]
    [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSpace D]
    (L : ℝ≥0) (τ t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    TheoremFamily (Setup X ℝ O Θ U T D) :=
  locateNear_theoremFamily (lipschitzCheck L) (Lipschitz.lipschitzSet X L)
    (ENNReal.ofReal (Fintype.card X)) (Lipschitz.lipschitz_localToGlobal L)
    (fun _ => (Set.toFinite _).measurableSet) τ t ht m

/-- Upward access monotonicity: every query-testable property lifts immediately to
`AccessModel.adaptive` and `AccessModel.whiteBox`. -/
theorem linearity_isBlackBoxTestable_adaptive {V : Type} [AddCommGroup V] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (hV : ∀ x : V, x + x = 0) (m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .adaptive {g : V → ZMod 2 | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set V)) f {g | Task.IsAddHom g} ≤ ε}) :=
  testable_of_le queries_le_adaptive (linearity_isBlackBoxTestable hV m₀ τ₀ hτ₀)

end InstanceTheoremFamilies

end OpenTheory.Theorems.Bridge.Testers
