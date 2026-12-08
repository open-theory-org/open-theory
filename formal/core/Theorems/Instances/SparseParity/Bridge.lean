import Assumptions.Instances.SparseParity
import Theorems.Bridge.EndToEndChain
import Theorems.Bridge.AdaptiveThresholds
import Theorems.Bridge.Testers.Instances
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! # End-to-End Bridge for Sparse Parity (`Theorems/Instances/SparseParity/Bridge.lean`)

Layer 5 (`Theorems.Instances.SparseParity.Bridge`) upgrades legacy `Bridge/Demo/SparseParity.lean`
and the sparse-parity adaptive-threshold chain from `Bridge/Demo/Thresholds.lean` directly onto the
Stage 2/3 spine (`Assumptions.Instances.SparseParity`, `Objects.BatchSetup`, `NearDetTask`,
`Theorems.Bridge.EndToEndChain`, `Theorems.Bridge.AdaptiveThresholds`,
`Theorems.Bridge.Testers.Instances`, `Problems.BlackBoxTesterCert`,
`Problems.CoupledEmpiricalBridgeContract`, `Problems.TheoremFamily`, and `Problems.Dominates`):

1. **Additive / Parity Representation & Region Grounding**:
   - `parity S = SparseParity.parityTarget d S` is additive (`Task.IsAddHom`), realized by the
     linear-readout architecture
     `parityArchitecture d : Architecture (Fin d → ZMod 2) (ZMod 2) (Fin d → ZMod 2)`
     with `2 ^ d` parameters (`card_params`), and every additive function on `𝔽₂ᵈ` is realized by
     `parityArchitecture d` (`realizes_isAddHom`).
   - Exact region inclusions connecting `Assumptions.Instances.SparseParity.region` and
     `Assumptions.Instances.SparseParity.kSparseRegion` to `NearDetTask 0 {g | Task.IsAddHom g}`.
2. **Fixed-Threshold & Adaptive-Threshold End-to-End Chains**:
   - `sparseParity_chain`: BLR linearity test (`m` random pairs) + `n`-sample ERM over `𝔽₂ᵈ`
     with failure probability `≤ max (exp (-2 m t²)) δ` and risk
     `τ + t + 2 √(log (2 · 2ᵈ / δ) / (2 n))`.
   - `sparseParity_chain_adaptive` (relocated from legacy `Bridge/Demo/Thresholds.lean`):
     data-selected threshold grid `τ : Fin K → ℝ` via `FirstAccepts` with failure probability
     `≤ K · exp (-2 m t²) + δ` and risk `τ k + t + 2 √(log (2 · 2ᵈ / δ) / (2 n))`.
3. **Canonical `Problems` Certificates, `TheoremFamily`s, and Kernel-Checked Dominance**:
   - `sparseParity_linearityTesterCert` (`.queries`) & `sparseParity_adaptiveGridTesterCert`
     (`.adaptive`), plus `sparseParity_coupledContract` and `sparseParity_adaptiveCoupledContract`.
   - `sparseParity_chain_theoremFamily` and `sparseParity_chain_adaptive_theoremFamily` with
     kernel-checked `Problems.Dominates` edges:
     * `generalChain_dominates_sparseParityChain` (general `EndToEndChain.chain_theoremFamily`
       dominates the specialized sparse-parity chain);
     * `generalAdaptiveChain_dominates_sparseParityAdaptive` (general
       `AdaptiveThresholds.chainAdaptive_theoremFamily` dominates the specialized adaptive chain);
     * `sparseParity_fixedThreshold_dominates_singletonAdaptive` (fixed-threshold `max` strictly
       tightens singleton-grid `K = 1` adaptive union bound).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Objective OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Instances
open OpenTheory.Problems
open OpenTheory.Theorems.Bridge OpenTheory.Theorems.Bridge.EndToEndChain
open OpenTheory.Theorems.Bridge.AdaptiveThresholds OpenTheory.Theorems.Bridge.Testers
open scoped ENNReal NNReal BigOperators

namespace OpenTheory.Theorems.Instances.SparseParity.Bridge

/-! ## Section 1: Parity Representation, Realizability, and Canonical Region Inclusions -/

/-- The parity function on a subset `S ⊆ Fin d` over `𝔽₂ᵈ`, definitionally equal to
`Assumptions.Instances.SparseParity.parityTarget d S`. -/
def parity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ZMod 2) : ZMod 2 :=
  SparseParity.parityTarget d S x

theorem parity_eq_sum {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ZMod 2) :
    parity S x = ∑ i ∈ S, x i := rfl

theorem parity_eq_parityTarget {d : ℕ} (S : Finset (Fin d)) :
    parity S = SparseParity.parityTarget d S := rfl

/-- The linear-readout architecture over `𝔽₂ᵈ`: parameter `w : Fin d → ZMod 2` evaluates to the
`𝔽₂`-inner product `x ↦ ∑ i, w i * x i`. -/
def parityArchitecture (d : ℕ) :
    (Fin d → ZMod 2) → (Fin d → ZMod 2) → ZMod 2 :=
  fun w x => ∑ i, w i * x i

/-- The indicator vector of `S ⊆ Fin d` in `𝔽₂ᵈ`. -/
def parity_indicator {d : ℕ} (S : Finset (Fin d)) : Fin d → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

/-- Every parity function is an additive homomorphism on `𝔽₂ᵈ`. -/
theorem parity_isAddHom {d : ℕ} (S : Finset (Fin d)) :
    Task.IsAddHom (parity S) :=
  SparseParity.parityTarget_isAddHom d S

/-- Evaluating `parityArchitecture d` at `parity_indicator S` yields `parity S`. -/
theorem parity_indicator_eval {d : ℕ} (S : Finset (Fin d)) :
    parityArchitecture d (parity_indicator S) = parity S := by
  ext x
  simp [parityArchitecture, parity_indicator, parity, SparseParity.parityTarget]

/-- `parityArchitecture d` realizes every parity function `parity S`. -/
theorem realizes_parity {d : ℕ} (S : Finset (Fin d)) :
    Architecture.Realizes (parityArchitecture d) (parity S) :=
  ⟨parity_indicator S, parity_indicator_eval S⟩

private theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every additive function `g : (Fin d → ZMod 2) → ZMod 2` is realized by
`parityArchitecture d` (at parameter `i ↦ g (Pi.single i 1)`). -/
theorem realizes_isAddHom {d : ℕ} {g : (Fin d → ZMod 2) → ZMod 2}
    (hg : Task.IsAddHom g) :
    Architecture.Realizes (parityArchitecture d) g := by
  obtain ⟨h, rfl⟩ := hg
  refine ⟨fun i => h (Pi.single i 1), ?_⟩
  ext x
  have hx : x = ∑ i : Fin d, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsingle : ∀ i : Fin d, h (Pi.single i (x i)) = h (Pi.single i 1) * x i := by
    intro i
    rcases zmod2_cases (x i) with h0 | h1
    · simp [h0]
    · simp [h1]
  conv_rhs => rw [hx, map_sum]
  simp only [parityArchitecture]
  refine Finset.sum_congr rfl fun i _ => (hsingle i).symm

/-- Every element of `𝔽₂ᵈ` has order dividing `2`: `x + x = 0`. -/
theorem add_self_eq_zero {d : ℕ} (x : Fin d → ZMod 2) : x + x = 0 := by
  ext i
  rcases zmod2_cases (x i) with h0 | h1
  · simp [h0]
  · simp only [Pi.add_apply, Pi.zero_apply, h1]
    decide

/-- The parameter space `Fin d → ZMod 2` of `parityArchitecture d` has cardinality `2 ^ d`. -/
theorem card_params (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  simp [ZMod.card]

/-- Any setup whose deterministic task is `parity S` lies in `NearDetTask 0 {g | Task.IsAddHom g}`
(zero distance to the additive-task class). -/
theorem parity_mem_near {d : ℕ} {O Θ U T D : Type*} [Zero T]
    [MeasurableSpace U] [MeasurableSpace D]
    (s : Setup (Fin d → ZMod 2) (ZMod 2) O Θ U T D)
    (S : Finset (Fin d)) (hf : Task.Deterministic s.world.task (parity S)) :
    s ∈ (NearDetTask 0 {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g} :
      Region (Fin d → ZMod 2) (ZMod 2) O Θ U T D) :=
  taskIn_subset_nearDetTask_zero ⟨parity S, parity_isAddHom S, hf⟩

/-- Every setup in `Assumptions.Instances.SparseParity.region d S` lies in
`NearDetTask 0 {g | Task.IsAddHom g}`. -/
theorem region_subset_nearDetTask {d n : ℕ} {O Θ U : Type*} [MeasurableSpace U]
    (S : Finset (Fin d)) :
    (SparseParity.region d S O Θ U n) ⊆
      NearDetTask 0 {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g} := by
  intro s hs
  have hdet : Task.Deterministic s.world.task (parity S) := by
    rw [hs.2.1]
    exact SparseParity.parityTask_deterministic d S
  exact parity_mem_near s S hdet

/-- Every setup in `Assumptions.Instances.SparseParity.kSparseRegion d k` lies in
`NearDetTask 0 {g | Task.IsAddHom g}`. -/
theorem kSparseRegion_subset_nearDetTask {d k n : ℕ} {O Θ U : Type*} [MeasurableSpace U] :
    (SparseParity.kSparseRegion d k O Θ U n) ⊆
      NearDetTask 0 {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g} := by
  intro s hs
  rcases hs with ⟨_, J, _, htask, _⟩
  have hdet : Task.Deterministic s.world.task (parity J) := by
    rw [htask]
    exact SparseParity.parityTask_deterministic d J
  exact parity_mem_near s J hdet

/-! ## Section 2: Fixed-Threshold & Adaptive-Threshold End-to-End Chains on `BatchSetup` -/

/-- The uniform probability measure on `𝔽₂ᵈ`. -/
abbrev unifF2 (d : ℕ) : Measure (Fin d → ZMod 2) :=
  uniformOn (Set.univ : Set (Fin d → ZMod 2))

/-- The uniform BLR query-pair probability measure on `𝔽₂ᵈ × 𝔽₂ᵈ`. -/
abbrev blrQueryLaw (d : ℕ) : Measure ((Fin d → ZMod 2) × (Fin d → ZMod 2)) :=
  uniformOn (Set.univ : Set ((Fin d → ZMod 2) × (Fin d → ZMod 2)))

instance instIsProbabilityMeasureUnifF2 (d : ℕ) : IsProbabilityMeasure (unifF2 d) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

instance instIsProbabilityMeasureBlrQueryLaw (d : ℕ) : IsProbabilityMeasure (blrQueryLaw d) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- **End-to-end sparse parity bridge (`sparseParity_chain`)**:
under uniform inputs on `𝔽₂ᵈ`, `n` IID labeled training examples, zero-one loss, the `2 ^ d`-state
linear readout `parityArchitecture d`, and an ERM `erm`, running `m` random BLR linearity queries
at pre-committed acceptance threshold `τ ≥ 0` certifies that with probability at least
`1 - max (exp (-2 m t²)) δ` over independent `(qs, S)`, whenever the BLR test accepts, the task
lies in `NearDetTask (τ + t) {g | Task.IsAddHom g}` and the ERM achieves population risk at most
`τ + t + 2 √(log (2 · 2ᵈ / δ) / (2 n))`. -/
theorem sparseParity_chain {d n : ℕ} {U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
    (hpop : s.world.population = unifF2 d)
    {f : (Fin d → ZMod 2) → ZMod 2} (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = parityArchitecture d)
    (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw (blrQueryLaw d) m).prod s.sampling)
        {p | Accepts linearityCheck f τ p.1 ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal (τ + t)) {g | Task.IsAddHom g} ∧
            realRisk s (erm p.2) ≤
              τ + t + 2 * √(Real.log (2 * ((2 ^ d : ℕ) : ℝ) / δ) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  have : IsProbabilityMeasure s.world.population := by
    rw [hpop]
    infer_instance
  have hreal : ∀ g ∈ {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g},
      Architecture.Realizes s.model g := by
    intro g hg
    rw [hmodel]
    exact realizes_isAddHom hg
  have hmeas : ∀ θ, Measurable (pointLossReal s θ) := fun _ => measurable_of_finite _
  have hL : rej (blrQueryLaw d) linearityCheck f < (⊤ : ℝ≥0∞) →
      distToSet s.world.population f {g | Task.IsAddHom g} ≤
        1 * rej (blrQueryLaw d) linearityCheck f := by
    intro _
    rw [hpop]
    exact linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero f
  have hraw := chain s hf hS hloss hmeas (Set.toFinite _) hreal
    (Set.toFinite _).measurableSet (c := 1) (ρ := ⊤) ENNReal.one_ne_top hL erm herm
    hn hτ ht le_top hδ hδ1 m
  simpa only [one_mul, ENNReal.toReal_one, card_params d] using hraw

/-- **Adaptive-threshold sparse parity bridge (`sparseParity_chain_adaptive`)**, relocated from
legacy `Bridge/Demo/Thresholds.lean` onto the Stage 2/3 spine:
choosing the first accepting threshold `τ k` from a pre-committed finite grid `τ : Fin K → ℝ`
certifies with probability at least `1 - (K · exp (-2 m t²) + δ)` that `s` is
`(τ k + t)`-near additive and the ERM achieves risk
`τ k + t + 2 √(log (2 · 2ᵈ / δ) / (2 n))`. -/
theorem sparseParity_chain_adaptive {d n K : ℕ} {U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
    (hpop : s.world.population = unifF2 d)
    {f : (Fin d → ZMod 2) → ZMod 2} (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = parityArchitecture d)
    (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw (blrQueryLaw d) m).prod s.sampling)
        {p | ∃ k, FirstAccepts linearityCheck f τ p.1 k ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal (τ k + t)) {g | Task.IsAddHom g} ∧
            realRisk s (erm p.2) ≤
              τ k + t + 2 * √(Real.log (2 * ((2 ^ d : ℕ) : ℝ) / δ) / (2 * n)))} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ := by
  have : IsProbabilityMeasure s.world.population := by
    rw [hpop]
    infer_instance
  have hreal : ∀ g ∈ {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g},
      Architecture.Realizes s.model g := by
    intro g hg
    rw [hmodel]
    exact realizes_isAddHom hg
  have hmeas : ∀ θ, Measurable (pointLossReal s θ) := fun _ => measurable_of_finite _
  have hL : rej (blrQueryLaw d) linearityCheck f < (⊤ : ℝ≥0∞) →
      distToSet s.world.population f {g | Task.IsAddHom g} ≤
        1 * rej (blrQueryLaw d) linearityCheck f := by
    intro _
    rw [hpop]
    exact linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero f
  have hraw := chain_adaptive s hf hS hloss hmeas (Set.toFinite _) hreal
    (Set.toFinite _).measurableSet (c := 1) (ρ := ⊤) ENNReal.one_ne_top hL erm herm
    hn τ hτ ht (fun _ => le_top) hδ hδ1 m
  simpa only [one_mul, ENNReal.toReal_one, card_params d] using hraw

/-! ## Section 3: Canonical `Problems` Certificates & Coupled Contracts -/

/-- `Problems.BlackBoxTesterCert` at `AccessModel.queries` for BLR linearity on `𝔽₂ᵈ`. -/
def sparseParity_linearityTesterCert (d m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    BlackBoxTesterCert ((Fin d → ZMod 2) → ZMod 2)
      (Fin m₀ → ((Fin d → ZMod 2) × (Fin d → ZMod 2)) × Bool)
      {g | Task.IsAddHom g}
      (fun ε => {f | distToSet (unifF2 d) f {g | Task.IsAddHom g} ≤ ε}) :=
  linearityTesterCert (V := Fin d → ZMod 2) add_self_eq_zero m₀ τ₀ hτ₀

/-- `Problems.BlackBoxTesterCert` at `AccessModel.adaptive` for adaptive-grid BLR testing on `𝔽₂ᵈ`. -/
def sparseParity_adaptiveGridTesterCert (d m₀ : ℕ) {K : ℕ} (hK : 0 < K) (τ : Fin K → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) :
    BlackBoxTesterCert ((Fin d → ZMod 2) → ZMod 2)
      (Fin m₀ → ((Fin d → ZMod 2) × (Fin d → ZMod 2)) × Bool)
      {g | Task.IsAddHom g}
      (fun ε => {f | distToSet (unifF2 d) f {g | Task.IsAddHom g} ≤ ε}) :=
  adaptiveGridTesterCert
    (P := unifF2 d) (Q := blrQueryLaw d) (check := linearityCheck)
    (R := {g | Task.IsAddHom g}) (c := 1)
    (linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero)
    (fun _ => (Set.toFinite _).measurableSet)
    (fun _ hf => rej_eq_zero_of_forall (linearityCheck_of_isAddHom hf))
    hK τ hτ m₀

/-- Sparse-parity additivity is `Problems.IsBlackBoxTestable` at `AccessModel.queries`. -/
theorem sparseParity_isBlackBoxTestable_queries (d m₀ : ℕ) (τ₀ : ℝ) (hτ₀ : 0 ≤ τ₀) :
    IsBlackBoxTestable .queries
      {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g}
      (fun ε => {f | distToSet (unifF2 d) f {g | Task.IsAddHom g} ≤ ε}) :=
  linearity_isBlackBoxTestable (V := Fin d → ZMod 2) add_self_eq_zero m₀ τ₀ hτ₀

/-- Sparse-parity additivity is `Problems.IsBlackBoxTestable` at `AccessModel.adaptive`. -/
theorem sparseParity_isBlackBoxTestable_adaptive (d m₀ : ℕ) {K : ℕ} (hK : 0 < K)
    (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k) :
    IsBlackBoxTestable .adaptive
      {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g}
      (fun ε => {f | distToSet (unifF2 d) f {g | Task.IsAddHom g} ≤ ε}) :=
  ⟨Fin m₀ → ((Fin d → ZMod 2) × (Fin d → ZMod 2)) × Bool, inferInstance,
    sparseParity_adaptiveGridTesterCert d m₀ hK τ hτ, le_rfl⟩

/-- `Problems.CoupledEmpiricalBridgeContract` for the fixed-threshold sparse-parity chain. -/
def sparseParity_coupledContract {d n : ℕ} {U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
    (hpop : s.world.population = unifF2 d)
    {f : (Fin d → ZMod 2) → ZMod 2} (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = parityArchitecture d)
    (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    CoupledEmpiricalBridgeContract
      (Fin m → (Fin d → ZMod 2) × (Fin d → ZMod 2))
      (Fin n → (Fin d → ZMod 2) × ZMod 2) :=
  letI : IsProbabilityMeasure s.world.population := by rw [hpop]; infer_instance
  ermChainCoupledContract s hf hS hloss (fun _ => measurable_of_finite _) (Set.toFinite _)
    (fun g hg => by rw [hmodel]; exact realizes_isAddHom hg)
    (Set.toFinite _).measurableSet (c := 1) (ρ := ⊤) ENNReal.one_ne_top
    (fun _ => by rw [hpop]; exact linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero f)
    erm herm hn hτ ht le_top hδ hδ1 m

/-- `Problems.CoupledEmpiricalBridgeContract` for the adaptive-threshold sparse-parity chain. -/
def sparseParity_adaptiveCoupledContract {d n K : ℕ} {U : Type*} [MeasurableSpace U]
    (s : BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
    (hpop : s.world.population = unifF2 d)
    {f : (Fin d → ZMod 2) → ZMod 2} (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hmodel : s.model = parityArchitecture d)
    (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    CoupledEmpiricalBridgeContract
      (Fin m → (Fin d → ZMod 2) × (Fin d → ZMod 2))
      (Fin n → (Fin d → ZMod 2) × ZMod 2) :=
  letI : IsProbabilityMeasure s.world.population := by rw [hpop]; infer_instance
  adaptiveChainCoupledContract s hf hS hloss (fun _ => measurable_of_finite _) (Set.toFinite _)
    (fun g hg => by rw [hmodel]; exact realizes_isAddHom hg)
    (Set.toFinite _).measurableSet (c := 1) (ρ := ⊤) ENNReal.one_ne_top
    (fun _ => by rw [hpop]; exact linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero f)
    erm herm hn τ hτ ht (fun _ => le_top) hδ hδ1 m

/-! ## Section 4: `Problems.TheoremFamily` Exports & Kernel-Checked Dominance Edges -/

/-- The canonical region of sparse-parity bridge setups on `BatchSetup`: uniform inputs on `𝔽₂ᵈ`,
IID sampling, linear parity architecture `parityArchitecture d`, zero-one loss, deterministic task,
and an ERM selector `erm`. -/
def sparseParityBridgeRegion {d n : ℕ} {U : Type*} [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2)) :
    Set (BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n) :=
  {s | s.world.population = unifF2 d ∧
    Sampling.IID s.world.dataLaw s.sampling ∧
    s.model = parityArchitecture d ∧
    Objective.ZeroOne s.loss ∧
    (∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) ∧
    ∃ f : (Fin d → ZMod 2) → ZMod 2, Task.Deterministic s.world.task f}

/-- `Problems.TheoremFamily` packaging `sparseParity_chain` on `BatchSetup`. -/
def sparseParity_chain_theoremFamily {d n : ℕ} {U : Type*} [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (hn : 1 ≤ n) (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    TheoremFamily (BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n) where
  region := sparseParityBridgeRegion erm
  conclusion := fun s =>
    ∃ f : (Fin d → ZMod 2) → ZMod 2, Task.Deterministic s.world.task f ∧
      ((sampleLaw (blrQueryLaw d) m).prod s.sampling)
        {p | Accepts linearityCheck f τ p.1 ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal (τ + t)) {g | Task.IsAddHom g} ∧
            realRisk s (erm p.2) ≤
              τ + t + 2 * √(Real.log (2 * ((2 ^ d : ℕ) : ℝ) / δ) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ)
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs => by
    rcases hs with ⟨hpop, hS, hmodel, hloss, herm, f, hf⟩
    exact ⟨f, hf, sparseParity_chain s hpop hf hS hmodel hloss erm herm hn hτ ht hδ hδ1 m⟩

/-- `Problems.TheoremFamily` packaging `sparseParity_chain_adaptive` on `BatchSetup`. -/
def sparseParity_chain_adaptive_theoremFamily {d n K : ℕ} {U : Type*} [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (hn : 1 ≤ n) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    TheoremFamily (BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n) where
  region := sparseParityBridgeRegion erm
  conclusion := fun s =>
    ∃ f : (Fin d → ZMod 2) → ZMod 2, Task.Deterministic s.world.task f ∧
      ((sampleLaw (blrQueryLaw d) m).prod s.sampling)
        {p | ∃ k, FirstAccepts linearityCheck f τ p.1 k ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal (τ k + t)) {g | Task.IsAddHom g} ∧
            realRisk s (erm p.2) ≤
              τ k + t + 2 * √(Real.log (2 * ((2 ^ d : ℕ) : ℝ) / δ) / (2 * n)))} ≤
      (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs => by
    rcases hs with ⟨hpop, hS, hmodel, hloss, herm, f, hf⟩
    exact ⟨f, hf, sparseParity_chain_adaptive s hpop hf hS hmodel hloss erm herm hn τ hτ ht hδ hδ1 m⟩

/-- **Kernel-checked Dominance (`General ERM Chain ⪰ Sparse-Parity Chain`)**:
the general `EndToEndChain.chain_theoremFamily` instantiated at BLR linearity (`c = 1, ρ = ⊤`)
formally dominates `sparseParity_chain_theoremFamily` under `Problems.Dominates`. -/
theorem generalChain_dominates_sparseParityChain {d n : ℕ} {U : Type*} [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (hn : 1 ≤ n) (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    Dominates
      (chain_theoremFamily (U := U) (blrQueryLaw d) linearityCheck
        {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g} (Set.toFinite _)
        1 ⊤ ENNReal.one_ne_top erm hn τ t δ hτ ht le_top hδ hδ1 m).toClaimSpec
      (sparseParity_chain_theoremFamily (U := U) erm hn τ t δ hτ ht hδ hδ1 m).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with ⟨hpop, hS, hmodel, hloss, herm, f, hf⟩
    have hprob : IsProbabilityMeasure s.world.population := by
      rw [hpop]
      infer_instance
    refine ⟨hprob, hS, hloss, fun _ => measurable_of_finite _, ?_, herm, f, hf,
      (Set.toFinite _).measurableSet, fun _ => ?_⟩
    · intro g hg
      rw [hmodel]
      exact realizes_isAddHom hg
    · rw [hpop]
      exact linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero f
  · intro s _ hgen
    dsimp only [chain_theoremFamily, sparseParity_chain_theoremFamily] at hgen ⊢
    simpa only [one_mul, ENNReal.toReal_one, card_params d] using hgen

/-- **Kernel-checked Dominance (`General Adaptive Chain ⪰ Sparse-Parity Adaptive Chain`)**:
the general `AdaptiveThresholds.chainAdaptive_theoremFamily` instantiated at BLR linearity
formally dominates `sparseParity_chain_adaptive_theoremFamily` under `Problems.Dominates`. -/
theorem generalAdaptiveChain_dominates_sparseParityAdaptive {d n K : ℕ} {U : Type*}
    [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (hn : 1 ≤ n) (τ : Fin K → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    Dominates
      (chainAdaptive_theoremFamily (U := U) (blrQueryLaw d) linearityCheck
        {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g} (Set.toFinite _)
        1 ⊤ ENNReal.one_ne_top erm hn τ hτ t δ ht (fun _ => le_top) hδ hδ1 m).toClaimSpec
      (sparseParity_chain_adaptive_theoremFamily (U := U) erm hn τ hτ t δ ht hδ hδ1 m).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with ⟨hpop, hS, hmodel, hloss, herm, f, hf⟩
    have hprob : IsProbabilityMeasure s.world.population := by
      rw [hpop]
      infer_instance
    refine ⟨hprob, hS, hloss, fun _ => measurable_of_finite _, ?_, herm, f, hf,
      (Set.toFinite _).measurableSet, fun _ => ?_⟩
    · intro g hg
      rw [hmodel]
      exact realizes_isAddHom hg
    · rw [hpop]
      exact linearity_localToGlobal (V := Fin d → ZMod 2) add_self_eq_zero f
  · intro s _ hgen
    dsimp only [chainAdaptive_theoremFamily, sparseParity_chain_adaptive_theoremFamily] at hgen ⊢
    simpa only [one_mul, ENNReal.toReal_one, card_params d] using hgen

/-- **Kernel-checked Dominance (`Fixed-Threshold Sparse Parity ⪰ Singleton-Grid Adaptive`)**:
on a singleton threshold grid `τ : Fin 1 → ℝ`, the fixed-threshold `max (exp (-2 m t²)) δ`
sparse-parity chain formally dominates the singleton adaptive chain `exp (-2 m t²) + δ`
under `Problems.Dominates`. -/
theorem sparseParity_fixedThreshold_dominates_singletonAdaptive {d n : ℕ} {U : Type*}
    [MeasurableSpace U]
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (hn : 1 ≤ n) (τ₀ t δ : ℝ) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    Dominates
      (sparseParity_chain_theoremFamily (U := U) erm hn τ₀ t δ hτ₀ ht hδ hδ1 m).toClaimSpec
      (sparseParity_chain_adaptive_theoremFamily (U := U) erm hn
        (fun _ : Fin 1 => τ₀) (fun _ => hτ₀) t δ ht hδ hδ1 m).toClaimSpec := by
  refine ⟨Set.Subset.rfl, fun s _ hfixed => ?_⟩
  obtain ⟨f, hf, hbound⟩ := hfixed
  refine ⟨f, hf, ?_⟩
  have hsub :
      {p : (Fin m → (Fin d → ZMod 2) × (Fin d → ZMod 2)) ×
          (Fin n → (Fin d → ZMod 2) × ZMod 2) |
        ∃ k : Fin 1, FirstAccepts linearityCheck f (fun _ => τ₀) p.1 k ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal (τ₀ + t)) {g | Task.IsAddHom g} ∧
            realRisk s (erm p.2) ≤
              τ₀ + t + 2 * √(Real.log (2 * ((2 ^ d : ℕ) : ℝ) / δ) / (2 * n)))} ⊆
      {p : (Fin m → (Fin d → ZMod 2) × (Fin d → ZMod 2)) ×
          (Fin n → (Fin d → ZMod 2) × ZMod 2) |
        Accepts linearityCheck f τ₀ p.1 ∧
          ¬ (s ∈ NearDetTask (ENNReal.ofReal (τ₀ + t)) {g | Task.IsAddHom g} ∧
            realRisk s (erm p.2) ≤
              τ₀ + t + 2 * √(Real.log (2 * ((2 ^ d : ℕ) : ℝ) / δ) / (2 * n)))} := by
    rintro p ⟨_, hk, hfail⟩
    exact ⟨hk.1, hfail⟩
  have hmax_le :
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) ≤
        ((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) + ENNReal.ofReal δ := by
    simp only [Nat.cast_one, one_mul]
    exact max_le le_self_add le_add_self
  exact ((measure_mono hsub).trans hbound).trans hmax_le

/-- Tier-A non-vacuity witness for `sparseParityBridgeRegion` on any dimension `d`, support `S`,
and sample size `n`: taking `parityArchitecture d`, zero-one loss, uniform `𝔽₂ᵈ` population,
deterministic `parity S` task, IID `n`-sample, and any canonical ERM minimizer over the finite
parameter space `Fin d → ZMod 2`. -/
theorem sparseParityBridgeRegion_witnessed (d n : ℕ) (S : Finset (Fin d)) :
    ∃ erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2),
      Witnessed (sparseParityBridgeRegion (U := Unit) erm) := by
  let world : World (Fin d → ZMod 2) (ZMod 2) :=
    { population := unifF2 d
      task := SparseParity.parityTask d S }
  let s : BatchSetup (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) Unit n :=
    { world := world
      sampling := sampleLaw world.dataLaw n
      model := parityArchitecture d
      loss := (LossAtom.zeroOne (ZMod 2)).evalEReal
      algorithm :=
        { init := Measure.dirac Unit.unit
          stateLaw := fun _ _ => Measure.dirac Unit.unit
          stateLaw_zero := fun _ => rfl
          params := fun _ => 0 } }
  have hex : ∀ samp : Fin n → (Fin d → ZMod 2) × ZMod 2,
      ∃ θ : Fin d → ZMod 2, IsERM Set.univ (pointLossReal s) samp θ := by
    intro samp
    obtain ⟨θ, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d → ZMod 2))
      (fun θ => empRisk (pointLossReal s) samp θ) Finset.univ_nonempty
    exact ⟨θ, Set.mem_univ θ, fun θ' _ => hmin θ' (Finset.mem_univ θ')⟩
  classical
  let erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2) :=
    fun samp => (hex samp).choose
  refine ⟨erm, s, rfl, rfl, rfl, rfl, fun samp => (hex samp).choose_spec, parity S,
    SparseParity.parityTask_deterministic d S⟩

end OpenTheory.Theorems.Instances.SparseParity.Bridge
