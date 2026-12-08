import Theorems.Bridge.Basic
import Theorems.Bridge.Tester
import Theorems.Bridge.EndToEndChain
import Theorems.Bridge.Testers.LinearityZMod
import Theorems.Bridge.Testers.Instances
import Assumptions.Instances.ModArith
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Problems.BridgeContract
import Problems.Dominance
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # End-to-End Bridge Chain for Modular Addition (`Theorems/Instances/ModArith/Bridge/ModularAddition.lean`)

Layer 5 (`OpenTheory.Theorems.Instances.ModArith.Bridge.ModularAddition`) consolidates and grounds
all BLR modular-addition bridge theorems directly onto the Stage 2/3 spine (`Objects.BatchSetup`,
`Objects.Derived.{realRisk, pointLossReal}`, `Assumptions.Instances.ModArith.addTarget`,
`Assumptions.Lattice.NearDetTask`, `Problems.BlackBoxTesterCert`,
`Problems.CoupledEmpiricalBridgeContract`, `Problems.TheoremFamily`):

1. **BLR Completeness & Soundness for Modular Addition** (relocated cleanly from legacy
   `Bridge/LinearityZMod.lean` & `Bridge/Instances.lean` to sever the legacy core-Bridge ↔ ModArith
   coupling):
   - `modularAddition_complete`: `LinearityZMod.rej (addTarget p) = 0`;
   - `modularAddition_sound`: low additivity violation rate (`< 1/6`) plus strict majority shift
     votes `1` on generators `(1, 0)` and `(0, 1)` certifies proximity to `Task.GroupLaw`;
   - `modularAddition_localToGlobal_of_lt` and `locate_modularAddition` (via unified
     `Theorems.Bridge.locate_below`).
2. **Additive Architecture `pairLinear` & End-to-End Chain** (upgrading legacy
   `Bridge/Demo/ModularAddition.lean`):
   - `pairLinear (a, b) x = a * x.1 + b * x.2` realizes every additive map `(ZMod p)² → ZMod p`
     (`realizes_pairLinear`), with `(1, 1)` equal to `addTarget p` (`pairLinear_one_one`);
   - `modularAddition_chain`: on `(sampleLaw (uniformOn Set.univ) m).prod s.sampling`, either the
     BLR additivity tester rejects, or `s ∈ NearDetTask ((3 - √5)/2 · (τ + t)) {IsAddHom}` AND
     `realRisk s (erm S) ≤ (3 - √5)/2 · (τ + t) + 2 √((2 log p + log (2/δ)) / (2 n))`, with
     failure probability at most `max (exp (-2 m t²)) δ`.
3. **Typed Bridge Certificates & `TheoremFamily` Exports**:
   - `modularAdditionAddHomTesterCert` (`Problems.BlackBoxTesterCert` at `AccessModel.queries`),
   - `modularAddition_ermChainCoupledContract` (`Problems.CoupledEmpiricalBridgeContract`),
   - `modularAddition_chain_theoremFamily` (`Problems.TheoremFamily` on `BatchSetup`),
   - `locate_modularAddition_theoremFamily` (`Problems.TheoremFamily` on target functions).
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning Finset
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Instances.ModArith
open OpenTheory.Problems OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.Testers
open OpenTheory.Theorems.Bridge.EndToEndChain
open scoped ENNReal

namespace OpenTheory.Theorems.Instances.ModArith.Bridge.ModularAddition

private theorem zmodConst_nonneg : 0 ≤ (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

private theorem filter_congr_inst {α : Type*} (s : Finset α) {p₁ p₂ : α → Prop}
    {_ : DecidablePred p₁} {_ : DecidablePred p₂} (h : ∀ x, p₁ x ↔ p₂ x) :
    s.filter p₁ = s.filter p₂ := by
  ext x
  simp [h x]

/-! ## 1. BLR Completeness, Soundness & Thresholded Localization for Modular Addition -/

section BLRModArith

variable {p : ℕ} [NeZero p]

/-- The modular addition group law `addTarget p` passes every local additivity test. -/
theorem modularAddition_complete (p : ℕ) [NeZero p] :
    LinearityZMod.rej (addTarget p) = 0 :=
  LinearityZMod.rej_eq_zero_of_isAddHom (addTarget_isAddHom p)

/-- The two generator labels `(1, 0) ↦ 1` and `(0, 1) ↦ 1` uniquely identify the modular
addition group law among additive homomorphisms `(ZMod p)² →+ ZMod p`. -/
private theorem groupLaw_of_generators
    (g : ZMod p × ZMod p →+ ZMod p) (h₁ : g (1, 0) = 1) (h₂ : g (0, 1) = 1) :
    Task.GroupLaw (⇑g) := by
  funext ⟨a, b⟩
  have ha : g (a, 0) = a := by
    simpa [nsmul_eq_mul, h₁, ZMod.natCast_zmod_val] using g.map_nsmul a.val (1, 0)
  have hb : g (0, b) = b := by
    simpa [nsmul_eq_mul, h₂, ZMod.natCast_zmod_val] using g.map_nsmul b.val (0, 1)
  have hh := g.map_add (a, 0) (0, b)
  simpa [ha, hb] using hh

/-- A low additivity rejection rate (`< 1 / 6`) together with strict majority shift-votes `1`
on both generators `(1, 0)` and `(0, 1)` certifies proximity to `Task.GroupLaw`. -/
theorem modularAddition_sound (f : ZMod p × ZMod p → ZMod p)
    (h : LinearityZMod.rej f < 1 / 6)
    (h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1)
    (h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1) :
    ∃ g : ZMod p × ZMod p →+ ZMod p, Task.GroupLaw (⇑g) ∧
      LinearityZMod.dist f g ≤ ((3 - Real.sqrt 5) / 2) * LinearityZMod.rej f := by
  obtain ⟨g, -, hg, hd⟩ := LinearityZMod.blr f h
  have hg1 : g (1, 0) = 1 := LinearityZMod.majority_unique f (1, 0) (hg (1, 0)) h₁
  have hg2 : g (0, 1) = 1 := LinearityZMod.majority_unique f (0, 1) (hg (0, 1)) h₂
  have hlaw : Task.GroupLaw (⇑g) := groupLaw_of_generators g hg1 hg2
  exact ⟨g, hlaw, hd⟩

/-- **Thresholded local-to-global for modular addition:** when the additivity violation rate is
strictly below `1 / 6` and both generators `(1, 0)` and `(0, 1)` have strict majority shift-vote
`1`, the uniform distance to `Task.GroupLaw` (whose sole member is `addTarget p`) is at most
`((3 - √5) / 2) * rej`. -/
theorem modularAddition_localToGlobal_of_lt (f : ZMod p × ZMod p → ZMod p)
    (h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1)
    (h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1)
    (h : rej (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p))))
      linearityCheck f < ENNReal.ofReal (1 / 6)) :
    distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g} ≤
      ENNReal.ofReal ((3 - Real.sqrt 5) / 2) *
        rej (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p))))
          linearityCheck f := by
  classical
  rw [rej_linearityCheck_eq_zmod] at h ⊢
  have hlt : LinearityZMod.rej f < 1 / 6 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 6)).mp h
  obtain ⟨g, hg, hdist⟩ := modularAddition_sound f hlt h₁ h₂
  refine (distToSet_le (T := {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}) (g := ⇑g) hg).trans ?_
  rw [taskDist_uniformOn, ← ENNReal.ofReal_mul zmodConst_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [LinearityZMod.dist] at hdist
  exact (le_of_eq (congrArg (fun S : Finset (ZMod p × ZMod p) =>
    (S.card : ℝ) / Fintype.card (ZMod p × ZMod p))
    (filter_congr_inst univ fun _ => Iff.rfl))).trans hdist

/-- **Thresholded bridge localization for modular addition** (instantiating unified
`Theorems.Bridge.locate_below`): when both generators `(1, 0)` and `(0, 1)` have strict majority
shift-vote `1` and `τ + t ≤ 1 / 6` (`t ≥ 0`), the BLR additivity tester with threshold `τ` accepts
while `f` is farther than `((3 - √5) / 2) * (τ + t)` from `Task.GroupLaw` with probability at most
`exp (-2 * m * t ^ 2)`. -/
theorem locate_modularAddition (f : ZMod p × ZMod p → ZMod p)
    (h₁ : 1 / 2 < LinearityZMod.voteRate f (1, 0) 1)
    (h₂ : 1 / 2 < LinearityZMod.voteRate f (0, 1) 1)
    {τ t : ℝ} (ht : 0 ≤ t) (hθ : τ + t ≤ 1 / 6) (m : ℕ) :
    sampleLaw (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) :=
  locate_below
    (Q := uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) (τ := τ)
    (modularAddition_localToGlobal_of_lt f h₁ h₂) (ENNReal.ofReal_le_ofReal hθ)
    (Set.toFinite _).measurableSet ht m

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for additive maps `(ZMod p)² → ZMod p`
via BLR `linearityCheck` (`θ = 1 / 6`). -/
def modularAdditionAddHomTesterCert (p : ℕ) [NeZero p] (m₀ : ℕ) (τ₀ : ℝ)
    (hτ₀ : 0 ≤ τ₀) (hτθ : τ₀ ≤ 1 / 6) :
    BlackBoxTesterCert (ZMod p × ZMod p → ZMod p)
      (Fin m₀ → ((ZMod p × ZMod p) × (ZMod p × ZMod p)) × Bool)
      {g : ZMod p × ZMod p → ZMod p | Task.IsAddHom g}
      (fun ε => {f | distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
        {g | Task.IsAddHom g} ≤ ε}) :=
  zmodAdditivityTesterCert (G := ZMod p × ZMod p) (A := ZMod p) m₀ τ₀ hτ₀ hτθ

/-- `TheoremFamily` packaging `locate_modularAddition` on target functions
`ZMod p × ZMod p → ZMod p` (conditioned on the two generator majority votes). -/
def locate_modularAddition_theoremFamily (p : ℕ) [NeZero p]
    (τ t : ℝ) (ht : 0 ≤ t) (hθ : τ + t ≤ 1 / 6) (m : ℕ) :
    TheoremFamily (ZMod p × ZMod p → ZMod p) where
  region := {f | 1 / 2 < LinearityZMod.voteRate f (1, 0) 1 ∧
    1 / 2 < LinearityZMod.voteRate f (0, 1) 1}
  conclusion := fun f =>
    sampleLaw (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) m
        {qs | Accepts linearityCheck f τ qs ∧
          ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * ENNReal.ofReal (τ + t) <
            distToSet (uniformOn (Set.univ : Set (ZMod p × ZMod p))) f
              {g : ZMod p × ZMod p → ZMod p | Task.GroupLaw g}} ≤
      ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  family := .bridge
  signature := blackBoxLocateSignature
  proved := fun f hf => locate_modularAddition f hf.1 hf.2 ht hθ m

end BLRModArith

/-! ## 2. Additive Architecture `pairLinear` and the End-to-End Modular Addition Chain -/

section ChainModArith

variable {p : ℕ} [NeZero p]

/-- The additive architecture on `(ZMod p)²`: parameter `(a, b)` computes `a * x.1 + b * x.2`. -/
def pairLinear (w x : ZMod p × ZMod p) : ZMod p :=
  w.1 * x.1 + w.2 * x.2

/-- Every additive map `(ZMod p)² → ZMod p` is realized by `pairLinear` at `(g (1, 0), g (0, 1))`. -/
theorem realizes_pairLinear {g : ZMod p × ZMod p → ZMod p} (hg : Task.IsAddHom g) :
    Architecture.Realizes (pairLinear (p := p)) g := by
  obtain ⟨φ, rfl⟩ := hg
  refine ⟨(φ (1, 0), φ (0, 1)), funext fun x => ?_⟩
  have ha : φ (x.1, 0) = x.1 * φ (1, 0) := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using φ.map_nsmul x.1.val (1, 0)
  have hb : φ (0, x.2) = x.2 * φ (0, 1) := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using φ.map_nsmul x.2.val (0, 1)
  have hx : φ x = φ (x.1, 0) + φ (0, x.2) := by
    rw [← map_add]
    simp
  rw [hx, ha, hb, pairLinear]
  ring

omit [NeZero p] in
/-- The modular addition group law `addTarget p` is `pairLinear` at parameter `(1, 1)`. -/
theorem pairLinear_one_one : pairLinear (p := p) (1, 1) = addTarget p := by
  funext x
  simp [pairLinear, addTarget]

/-- **The modular addition end-to-end chain** grounded onto `Objects.BatchSetup`:
for a uniform population on `(ZMod p)²`, unknown noiseless target `f`, `n ≥ 1` IID examples,
architecture `pairLinear`, `Learner.Objective.ZeroOne` loss, and any ERM selector `erm` over its
`p²` parameters, drawing `m` uniform BLR query pairs with pre-committed threshold `τ ≥ 0` and
`t ≥ 0` satisfying `τ + t ≤ 1 / 6` certifies that the joint bad event (tester accepts AND either
`s ∉ NearDetTask (((3 - √5)/2) * (τ + t)) {IsAddHom}` or `realRisk s (erm S)` exceeds
`((3 - √5)/2) * (τ + t) + 2 * √((2 log p + log (2 / δ)) / (2 n))`) has probability at most
`max (exp (-2 * m * t ^ 2)) δ`. -/
theorem modularAddition_chain {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.world.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.world.task f) (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    ((sampleLaw (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) m).prod
        s.sampling)
        {pair | Accepts linearityCheck f τ pair.1 ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)))
              {g | Task.IsAddHom g} ∧
            realRisk s (erm pair.2) ≤ (3 - Real.sqrt 5) / 2 * (τ + t) +
              2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  have : IsProbabilityMeasure s.world.population := hP.probability
  have hκ : 0 ≤ (3 - Real.sqrt 5) / 2 := zmodConst_nonneg
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hlog : Real.log (2 * ((Fintype.card (ZMod p × ZMod p) : ℕ) : ℝ) / δ) =
      2 * Real.log p + Real.log (2 / δ) := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul,
      show (2 : ℝ) * (p * p) / δ = (p * p) * (2 / δ) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hp.ne']
    ring
  have hL : rej (uniformOn Set.univ) linearityCheck f < ENNReal.ofReal (1 / 6) →
      distToSet s.world.population f {g | Task.IsAddHom g} ≤
        ENNReal.ofReal ((3 - Real.sqrt 5) / 2) * rej (uniformOn Set.univ) linearityCheck f :=
    fun h => by
      rw [hP]
      exact localToGlobal_zmod_of_lt f h
  have h := EndToEndChain.chain s hf hS hloss (fun _ => measurable_of_countable _)
    (R := {g | Task.IsAddHom g}) (Set.toFinite _) (fun _ hg => hmodel ▸ realizes_pairLinear hg)
    (Set.toFinite _).measurableSet ENNReal.ofReal_ne_top hL erm herm hn hτ ht
    (ENNReal.ofReal_le_ofReal hτt) hδ hδ1 m
  rw [← hlog, ENNReal.ofReal_mul hκ]
  simpa only [ENNReal.toReal_ofReal hκ] using h

/-- `Problems.CoupledEmpiricalBridgeContract` packaging the modular-addition ERM chain with
explicit residual assumptions on `(sampleLaw (uniformOn Set.univ) m).prod s.sampling`. -/
def modularAddition_ermChainCoupledContract {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.world.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.world.task f) (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    CoupledEmpiricalBridgeContract
      (Fin m → (ZMod p × ZMod p) × (ZMod p × ZMod p))
      (Fin n → (ZMod p × ZMod p) × ZMod p) :=
  haveI : IsProbabilityMeasure s.world.population := hP.probability
  EndToEndChain.ermChainCoupledContract s hf hS hloss (fun _ => measurable_of_countable _)
    (R := {g | Task.IsAddHom g}) (Set.toFinite _) (fun _ hg => hmodel ▸ realizes_pairLinear hg)
    (Set.toFinite _).measurableSet ENNReal.ofReal_ne_top
    (fun h => by rw [hP]; exact localToGlobal_zmod_of_lt f h)
    erm herm hn hτ ht (ENNReal.ofReal_le_ofReal hτt) hδ hδ1 m

/-- Shared canonical `BatchRegion` for the modular-addition ERM end-to-end chains
(`ModularAddition` and `GroupLaw`). -/
def modularAdditionChainRegion (p : ℕ) [NeZero p] (U : Type*) [MeasurableSpace U] (n : ℕ)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) :
    BatchRegion (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n :=
  {s | Population.Uniform s.world.population ∧
    (∃ f : ZMod p × ZMod p → ZMod p, Task.Deterministic s.world.task f) ∧
    Sampling.IID s.world.dataLaw s.sampling ∧
    s.model = pairLinear ∧
    Objective.ZeroOne s.loss ∧
    ∀ S, IsERM Set.univ (pointLossReal s) S (erm S)}

/-- `TheoremFamily` packaging `modularAddition_chain` on `BatchSetup`. -/
def modularAddition_chain_theoremFamily (p : ℕ) [NeZero p] (U : Type*) [MeasurableSpace U]
    {n : ℕ} (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    TheoremFamily (BatchSetup (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n) where
  region := modularAdditionChainRegion p U n erm
  conclusion := fun s =>
    ∀ f : ZMod p × ZMod p → ZMod p, Task.Deterministic s.world.task f →
      ((sampleLaw (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) m).prod
          s.sampling)
          {pair | Accepts linearityCheck f τ pair.1 ∧
            ¬ (s ∈ NearDetTask (ENNReal.ofReal ((3 - Real.sqrt 5) / 2 * (τ + t)))
                {g | Task.IsAddHom g} ∧
              realRisk s (erm pair.2) ≤ (3 - Real.sqrt 5) / 2 * (τ + t) +
                2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)))} ≤
        max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ)
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs f hf => by
    rcases hs with ⟨hP, -, hS, hmodel, hloss, herm⟩
    exact modularAddition_chain s hP hf hS hmodel hloss erm herm hn hτ ht hτt hδ hδ1 m

end ChainModArith

end OpenTheory.Theorems.Instances.ModArith.Bridge.ModularAddition
