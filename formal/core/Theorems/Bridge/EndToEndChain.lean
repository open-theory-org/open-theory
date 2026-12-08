import Theorems.Bridge.Tester
import Theorems.Bridge.Transfer
import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Architecture
import Assumptions.Learner.Objective
import Problems.BridgeContract
import Problems.Dominance
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence

/-! # End-to-End Bridge Chain: Data → Certified Region → Theorem → Guarantee

Layer 5 (`Theorems.Bridge.EndToEndChain`) upgrades legacy `Bridge/Demo/Chain.lean` directly onto
the Layer 2–4 spine (`Objects.BatchSetup`, `Objects.Derived.{realRisk, pointLossReal}`,
`Assumptions.Lattice.NearDetTask`, `Assumptions.World.{Task, Sampling}`,
`Assumptions.Learner.{Architecture, Objective}`, `Problems.tester_compose_nearTransfer`,
`Problems.CoupledEmpiricalBridgeContract`, and `Problems.TheoremFamily`):

1. **Deduplicated Locate**: reuses `Theorems.Bridge.locate_below` directly (zero duplicate
   thresholded locate theorem).
2. **ERM on `NearDetTask`** (`erm_realRisk_le_of_nearDetTask`, `erm_realRisk_le_of_nearDetTask_delta`):
   for a `BatchSetup` with noiseless task within `η` of a finite target set `R`, IID sampling,
   `Learner.Objective.ZeroOne` loss, and a finite architecture realizing `R`, any ERM selector
   has population risk above `η + 2 * √(log (2 |Θ| / δ) / (2 n))` with probability at most `δ`.
3. **End-to-End Product-Space Chain (`chain`)**: on `(sampleLaw Q m).prod s.sampling`, either the
   tester rejects, OR `s ∈ NearDetTask (c * (τ + t)) R` AND the ERM's risk satisfies the bound,
   with failure probability `≤ max (exp (-2 m t²)) δ` (no union bound spent!).
4. **Contract Wiring (`fixedParam_tester_compose_transfer`, `ermChainCoupledContract`)**:
   wires fixed-parameter transfer explicitly through **`Problems.tester_compose_nearTransfer`** and
   packages the ERM end-to-end chain as a **`Problems.CoupledEmpiricalBridgeContract`** with
   explicit `residual_labels` and `chain_theoremFamily`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems OpenTheory.Theorems.Bridge
open scoped ENNReal

namespace OpenTheory.Theorems.Bridge.EndToEndChain

/-! ## Step 1: ERM on a `NearDetTask` Neighborhood of a Finite Target Set -/

section Learn

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- With a probability population and a noiseless task, `s.world.dataLaw` is a probability
measure. -/
theorem isProbabilityMeasure_dataLaw (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] {f : X → Y}
    (hf : Task.Deterministic s.world.task f) : IsProbabilityMeasure s.world.dataLaw := by
  have := hf.isMarkovKernel
  unfold World.dataLaw
  infer_instance

/-- **Real risk under `Learner.Objective.ZeroOne` loss** with a noiseless task equals
`(taskDist s.world.population (s.model θ) f).toReal`. -/
theorem realRisk_eq_taskDist [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    [IsFiniteMeasure s.world.population] {f : X → Y}
    (hf : Task.Deterministic s.world.task f)
    (hloss : Objective.ZeroOne s.loss) {θ : Θ}
    (hθ : Measurable (pointLossReal s θ)) :
    realRisk s θ = (taskDist s.world.population (s.model θ) f).toReal := by
  have hpoint : pointLossReal s θ = fun z : X × Y => if s.model θ z.1 = z.2 then (0 : ℝ) else 1 := by
    funext z
    unfold Objective.ZeroOne at hloss
    simp only [pointLossReal, pointLoss, hloss, EReal.toReal_coe]
  change (∫ z, pointLossReal s θ z ∂s.world.dataLaw) = _
  rw [hpoint] at hθ ⊢
  exact hf.zeroOne_realRisk_eq_taskDist s.world hθ

/-- Under `Learner.Objective.ZeroOne`, `pointLossReal s θ z ∈ [0, 1]`. -/
theorem pointLossReal_mem_Icc [DecidableEq Y] (s : BatchSetup X Y Y Θ U n)
    (hloss : Objective.ZeroOne s.loss) (θ : Θ) (z : X × Y) :
    pointLossReal s θ z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Objective.ZeroOne at hloss
  simp only [pointLossReal, pointLoss, hloss, EReal.toReal_coe]
  split_ifs <;> simp

/-- A finite target set at finite distance from `f` contains a closest target. -/
theorem exists_taskDist_le_of_nearDetTask {s : BatchSetup X Y Y Θ U n} {R : Set (X → Y)}
    (hR : R.Finite) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (hnear : s ∈ NearDetTask ε R) :
    ∃ f, Task.Deterministic s.world.task f ∧ ∃ g ∈ R, taskDist s.world.population f g ≤ ε := by
  obtain ⟨f, hf, hd⟩ := hnear
  have hne : R.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [distToSet_empty, top_le_iff] at hd
    exact hε hd
  obtain ⟨g, hgR, hgmin⟩ := Set.exists_min_image R (taskDist s.world.population f) hR hne
  exact ⟨f, hf, g, hgR, (le_iInf₂ hgmin : taskDist s.world.population f g ≤ _).trans hd⟩

/-- The architecture is nonempty when it realizes a target of a nonempty neighborhood. -/
theorem nonempty_of_nearDetTask {s : BatchSetup X Y Y Θ U n} {R : Set (X → Y)} (hR : R.Finite)
    (hreal : ∀ g ∈ R, Architecture.Realizes s.model g) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hnear : s ∈ NearDetTask ε R) : Nonempty Θ := by
  obtain ⟨-, -, g, hgR, -⟩ := exists_taskDist_le_of_nearDetTask hR hε hnear
  obtain ⟨θ, -⟩ := hreal g hgR
  exact ⟨θ⟩

/-- **ERM over a finite architecture on `NearDetTask`**: under IID sampling, `0–1` loss, and a
finite architecture realizing `R`, any ERM selector has population risk above `η + 2 ε` with
probability at most `2 |Θ| exp (-2 n ε²)`. -/
theorem erm_realRisk_le_of_nearDetTask [DecidableEq Y] [Fintype Θ] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hloss : Objective.ZeroOne s.loss) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {η : ℝ} (hη : 0 ≤ η) (hnear : s ∈ NearDetTask (ENNReal.ofReal η) R)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    s.sampling {S | η + 2 * ε < realRisk s (erm S)} ≤
      ENNReal.ofReal (2 * Fintype.card Θ * Real.exp (-2 * n * ε ^ 2)) := by
  obtain ⟨f, hf, g, hgR, hdg⟩ := exists_taskDist_le_of_nearDetTask hR ENNReal.ofReal_ne_top hnear
  have := isProbabilityMeasure_dataLaw s hf
  obtain ⟨θ₀, hθ₀⟩ := hreal g hgR
  have hrisk₀ : risk s.world.dataLaw (pointLossReal s) θ₀ ≤ η := by
    change realRisk s θ₀ ≤ η
    rw [realRisk_eq_taskDist s hf hloss (hmeas θ₀), hθ₀, taskDist_comm]
    exact ENNReal.toReal_le_of_le_ofReal hη hdg
  have hdev := finiteClass_measure_uniformDeviation_le (D := s.world.dataLaw)
    (ℓ := pointLossReal s) (Finset.univ : Finset Θ)
    (fun θ _ z => pointLossReal_mem_Icc s hloss θ z) (fun θ _ => hmeas θ) hn hε
  rw [Finset.card_univ] at hdev
  rw [hS]
  refine (measure_mono fun S hS' => ?_).trans hdev
  simp only [Set.mem_ofPred_eq] at hS' ⊢
  by_contra! hall
  have h1 := abs_le.mp (hall (erm S) (Finset.mem_univ _))
  have h2 := abs_le.mp (hall θ₀ (Finset.mem_univ _))
  have h3 := (herm S).2 θ₀ trivial
  change η + 2 * ε < risk s.world.dataLaw (pointLossReal s) (erm S) at hS'
  linarith [h1.1, h2.2]

/-- **Confidence form of `erm_realRisk_le_of_nearDetTask`**: with probability at least `1 - δ`,
the ERM's real risk is at most `η + 2 * √(log (2 |Θ| / δ) / (2 n))`. -/
theorem erm_realRisk_le_of_nearDetTask_delta [DecidableEq Y] [Fintype Θ]
    (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hloss : Objective.ZeroOne s.loss) (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {η : ℝ} (hη : 0 ≤ η) (hnear : s ∈ NearDetTask (ENNReal.ofReal η) R)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    s.sampling {S | η + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S)} ≤
      ENNReal.ofReal δ := by
  have := nonempty_of_nearDetTask hR hreal ENNReal.ofReal_ne_top hnear
  set N : ℝ := ((Fintype.card Θ : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log (2 * N / δ) with hL
  have hgt : 1 < 2 * N / δ := by
    rw [lt_div_iff₀ hδ]
    linarith
  have hLpos : 0 < L := Real.log_pos hgt
  have hε : 0 < √(L / (2 * n)) := Real.sqrt_pos.mpr (by positivity)
  refine (erm_realRisk_le_of_nearDetTask s hS hloss hmeas hR hreal hη hnear erm herm hn hε).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  rw [Real.sq_sqrt (by positivity)]
  have hexp : -2 * (n : ℝ) * (L / (2 * n)) = -L := by
    field_simp
  rw [hexp, Real.exp_neg, hL, Real.exp_log (by positivity)]
  field_simp
  rfl

end Learn

/-! ## Step 2: The End-to-End Product-Space Chain (`chain`) -/

section Chain

variable {X Y Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- **The end-to-end chain: data → certified `NearDetTask` region → ERM generalization guarantee.**
With probability at least `1 - max (exp (-2 m t²)) δ` over independent `(qs, S)`, either the tester
rejects, or `s ∈ NearDetTask (c * (τ + t)) R` AND
`realRisk s (erm S) ≤ c.toReal * (τ + t) + 2 * √(log (2 |Θ| / δ) / (2 n))`. -/
theorem chain [DecidableEq Y] [Fintype Θ] (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] {f : X → Y}
    (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling) (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} (hE : MeasurableSet {q | ¬ check f q})
    {c ρ : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : rej Q check f < ρ → distToSet s.world.population f R ≤ c * rej Q check f)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hρ : ENNReal.ofReal (τ + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw Q m).prod s.sampling)
        {p | Accepts check f τ p.1 ∧
          ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R ∧
            realRisk s (erm p.2) ≤
              c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  have := isProbabilityMeasure_dataLaw s hf
  have : IsProbabilityMeasure s.sampling := by rw [hS]; infer_instance
  have hηeq : ENNReal.ofReal (c.toReal * (τ + t)) = c * ENNReal.ofReal (τ + t) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  by_cases hnear : s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R
  · calc ((sampleLaw Q m).prod s.sampling) _
        ≤ ((sampleLaw Q m).prod s.sampling) (Set.univ ×ˢ {S | c.toReal * (τ + t) +
            2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S)}) :=
          measure_mono fun p hp => ⟨trivial, lt_of_not_ge fun h => hp.2 ⟨hnear, h⟩⟩
      _ = s.sampling {S | c.toReal * (τ + t) +
            2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S)} := by
          rw [Measure.prod_prod, measure_univ, one_mul]
      _ ≤ ENNReal.ofReal δ :=
          erm_realRisk_le_of_nearDetTask_delta s hS hloss hmeas hR hreal (by positivity)
            (hηeq ▸ hnear) erm herm hn hδ hδ1
      _ ≤ _ := le_max_right _ _
  · have hfar : c * ENNReal.ofReal (τ + t) < distToSet s.world.population f R := by
      by_contra h
      exact hnear ⟨f, hf, not_lt.mp h⟩
    calc ((sampleLaw Q m).prod s.sampling) _
        ≤ ((sampleLaw Q m).prod s.sampling)
            ({qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) <
              distToSet s.world.population f R} ×ˢ Set.univ) :=
          measure_mono fun p hp => ⟨⟨hp.1, hfar⟩, trivial⟩
      _ = sampleLaw Q m {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) <
              distToSet s.world.population f R} := by
          rw [Measure.prod_prod, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (Real.exp (-2 * m * t ^ 2)) := locate_below hL hρ hE ht m
      _ ≤ _ := le_max_left _ _

/-! ## Step 3: Wiring Through `Problems.tester_compose_nearTransfer` & Coupled Contracts -/

/-- Pullback of `detFixedParamTransferContract` onto a fixed-population deterministic `Setup`
fiber `DetSetupFiber`, matching the exact carrier of `localCheckSetupTesterCert`. -/
def detFiberTransferContract
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    (P : Measure X) (Tset : Set (X → Y)) (hT : ∀ g ∈ Tset, Measurable g)
    (θ : Θ) (B : ℝ) (hB0 : 0 ≤ B) :
    NearTransferContract (DetSetupFiber X Y O Θ U T D P) where
  channel := .fixedParam
  exactRegion := {s | s.val ∈ (TaskIn Tset : Region X Y O Θ U T D)}
  nearRegion := fun ε => {s | s.val ∈ (NearDetTask ε Tset : Region X Y O Θ U T D)}
  exact_subset_near_zero := fun _ hs => taskIn_subset_nearDetTask_zero hs
  near_mono := fun _ _ hle _ hs => NearDetTask.mono hle hs
  sameContext := fun s s' =>
    s'.val.world.population = s.val.world.population ∧
    s'.val.model = s.val.model ∧ s'.val.loss = s.val.loss
  residual :=
    { labels :=
        [ "fixed-parameter-theta (not trained on task-dependent sample)",
          "finite-population",
          "bounded-loss-in-[0,B]",
          "measurable-pointLossReal" ]
      holds := fun s => s.val ∈ DetRiskRegular B θ }
  observable := fun s => realRisk s.val θ
  penalty := fun ε => B * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact =>
    realRisk_le_of_nearDetTask hT hB0 hε hs hreg fun g hgT hg =>
      hexact
        ⟨retaskDet s.val hg, s.property.1, g, fun x => Kernel.deterministic_apply hg x⟩
        (retaskDet_mem_taskIn s.val hgT hg) ⟨rfl, rfl, rfl⟩

/-- **End-to-end fixed-parameter Bridge composition via `Problems.tester_compose_nearTransfer`**:
composes `localCheckSetupTesterCert` directly with `detFiberTransferContract` through the Stage 2
kernel composition theorem `Problems.tester_compose_nearTransfer`. -/
theorem fixedParam_tester_compose_transfer
    {X Y O Θ U T D 𝒬 : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace U] [MeasurableSpace D] [MeasurableSpace 𝒬]
    {P : Measure X} {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} {Tset : Set (X → Y)} (hT : ∀ g ∈ Tset, Measurable g)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : LocalToGlobal P Q check Tset c)
    (hmeas : ∀ f : X → Y, MeasurableSet {q | ¬ check f q})
    (hcomp : ∀ f ∈ Tset, rej Q check f = 0)
    (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B)
    (m₀ : ℕ) (τ₀ t : ℝ) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t)
    (s : DetSetupFiber X Y O Θ U T D P)
    (hreg : s.val ∈ DetRiskRegular B θ)
    (hretask : s.val ∈ DetRetaskBound Tset θ b) :
    ((sampleLaw Q m₀).map (queryOutcomeMap check s.target (m₀ := m₀)))
        {ω | acceptsTranscript τ₀ ω ∧
          b + B * (c * ENNReal.ofReal (τ₀ + t)).toReal < realRisk s.val θ} ≤
      ENNReal.ofReal (Real.exp (-2 * m₀ * t ^ 2)) := by
  have hfin : c * ENNReal.ofReal (τ₀ + t) ≠ ⊤ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  exact tester_compose_nearTransfer
    (detFiberTransferContract P Tset hT θ B hB0)
    (localCheckSetupTesterCert hL hmeas hcomp m₀ τ₀ hτ₀)
    s m₀ τ₀ t b ht hfin hreg fun s' hs' hctx => by
      obtain ⟨g, hgT, hgdet⟩ := hs'
      have hge : s'.val.world.task = Kernel.deterministic g (hT g hgT) :=
        Task.Deterministic.eq_deterministic hgdet
      have hdata : dataLaw s'.val = dataLaw (retaskDet s.val (hT g hgT)) := by
        show s'.val.world.population ⊗ₘ s'.val.world.task =
          s.val.world.population ⊗ₘ Kernel.deterministic g (hT g hgT)
        rw [hctx.1, hge]
      have hpl : pointLossReal s'.val θ = pointLossReal (retaskDet s.val (hT g hgT)) θ := by
        funext z
        simp only [pointLossReal, pointLoss, hctx.2.1, hctx.2.2, retaskDet, Setup.withTask]
      have hrisk : realRisk s'.val θ = realRisk (retaskDet s.val (hT g hgT)) θ := by
        change (∫ z, pointLossReal s'.val θ z ∂dataLaw s'.val) =
          ∫ z, pointLossReal (retaskDet s.val (hT g hgT)) θ z ∂dataLaw (retaskDet s.val (hT g hgT))
        rw [hdata, hpl]
      change realRisk s'.val θ ≤ b
      rw [hrisk]
      exact hretask g hgT (hT g hgT)

/-- **`Problems.CoupledEmpiricalBridgeContract` for the ERM end-to-end chain**: explicitly surfaces
all residual assumptions (`IID`, `ZeroOne`, `Realizes`, fixed threshold `τ`) on the coupled
product probability space `(sampleLaw Q m).prod s.sampling`. -/
def ermChainCoupledContract [DecidableEq Y] [Fintype Θ]
    (s : BatchSetup X Y Y Θ U n)
    [IsProbabilityMeasure s.world.population] {f : X → Y}
    (hf : Task.Deterministic s.world.task f)
    (hS : Sampling.IID s.world.dataLaw s.sampling)
    (hloss : Objective.ZeroOne s.loss)
    (hmeas : ∀ θ, Measurable (pointLossReal s θ))
    {R : Set (X → Y)} (hR : R.Finite) (hreal : ∀ g ∈ R, Architecture.Realizes s.model g)
    {𝒬 : Type*} [MeasurableSpace 𝒬] {Q : Measure 𝒬} [IsProbabilityMeasure Q]
    {check : (X → Y) → 𝒬 → Prop} (hE : MeasurableSet {q | ¬ check f q})
    {c ρ : ℝ≥0∞} (hc : c ≠ ⊤)
    (hL : rej Q check f < ρ → distToSet s.world.population f R ≤ c * rej Q check f)
    (erm : (Fin n → X × Y) → Θ) (herm : ∀ S, IsERM Set.univ (pointLossReal s) S (erm S))
    (hn : 1 ≤ n) {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hρ : ENNReal.ofReal (τ + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    CoupledEmpiricalBridgeContract (Fin m → 𝒬) (Fin n → X × Y) where
  μ₁ := sampleLaw Q m
  μ₂ := s.sampling
  prob₁ := inferInstance
  prob₂ := by
    have := isProbabilityMeasure_dataLaw s hf
    rw [hS]
    infer_instance
  accept₁ := {qs | Accepts check f τ qs}
  accept₂ := Set.univ
  bad₁ := {qs | Accepts check f τ qs ∧ c * ENNReal.ofReal (τ + t) < distToSet s.world.population f R}
  bad₂ := {S | s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R ∧
    c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) < realRisk s (erm S)}
  jointBad := {p | ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R ∧
    realRisk s (erm p.2) ≤
      c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))}
  δ₁ := ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))
  δ₂ := ENNReal.ofReal δ
  residual := True
  residual_labels :=
    [ "independent-query-and-train-samples",
      "iid-training-sample",
      "zero-one-loss",
      "finite-architecture-realizing-R",
      "pre-committed-threshold-tau" ]
  bound₁ := fun _ => locate_below hL hρ hE ht m
  bound₂ := fun _ => by
    by_cases hnear : s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R
    · have hηeq : ENNReal.ofReal (c.toReal * (τ + t)) = c * ENNReal.ofReal (τ + t) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
      have hsub : {S | s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R ∧
            c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) <
              realRisk s (erm S)} ⊆
          {S | c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) <
            realRisk s (erm S)} :=
        fun _ h => h.2
      exact (measure_mono hsub).trans
        (erm_realRisk_le_of_nearDetTask_delta s hS hloss hmeas hR hreal (by positivity)
          (hηeq ▸ hnear) erm herm hn hδ hδ1)
    · have hemp : {S | s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R ∧
          c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)) <
            realRisk s (erm S)} = ∅ := by
        ext S; simp [hnear]
      rw [hemp, measure_empty]
      exact zero_le
  joint_subset := fun _ => by
    rintro ⟨qs, S⟩ ⟨⟨hacc, -⟩, hfail⟩
    by_cases hnear : s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R
    · exact Or.inr ⟨trivial, hnear, lt_of_not_ge fun h => hfail ⟨hnear, h⟩⟩
    · refine Or.inl ⟨⟨hacc, ?_⟩, trivial⟩
      by_contra hle
      exact hnear ⟨f, hf, not_lt.mp hle⟩

/-- `TheoremFamily` packaging the end-to-end ERM chain on `BatchSetup`. -/
def chain_theoremFamily [DecidableEq Y] [Fintype Θ]
    {𝒬 : Type*} [MeasurableSpace 𝒬] (Q : Measure 𝒬) [IsProbabilityMeasure Q]
    (check : (X → Y) → 𝒬 → Prop) (R : Set (X → Y)) (hR : R.Finite)
    (c ρ : ℝ≥0∞) (hc : c ≠ ⊤)
    (erm : (Fin n → X × Y) → Θ) (hn : 1 ≤ n)
    (τ t δ : ℝ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hρ : ENNReal.ofReal (τ + t) ≤ ρ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    TheoremFamily (BatchSetup X Y Y Θ U n) where
  region := {s |
    IsProbabilityMeasure s.world.population ∧
    Sampling.IID s.world.dataLaw s.sampling ∧
    Objective.ZeroOne s.loss ∧
    (∀ θ, Measurable (pointLossReal s θ)) ∧
    (∀ g ∈ R, Architecture.Realizes s.model g) ∧
    (∀ S, IsERM Set.univ (pointLossReal s) S (erm S)) ∧
    ∃ f : X → Y, Task.Deterministic s.world.task f ∧
      MeasurableSet {q | ¬ check f q} ∧
      (rej Q check f < ρ → distToSet s.world.population f R ≤ c * rej Q check f)}
  conclusion := fun s =>
    ∃ f : X → Y, Task.Deterministic s.world.task f ∧
      ((sampleLaw Q m).prod s.sampling)
        {p | Accepts check f τ p.1 ∧
          ¬ (s ∈ NearDetTask (c * ENNReal.ofReal (τ + t)) R ∧
            realRisk s (erm p.2) ≤
              c.toReal * (τ + t) + 2 * √(Real.log (2 * Fintype.card Θ / δ) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ)
  family := .bridge
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun s hs => by
    rcases hs with ⟨hprob, hS, hloss, hmeas, hreal, herm, f, hf, hE, hL⟩
    exact ⟨f, hf, chain s hf hS hloss hmeas hR hreal hE hc hL erm herm hn hτ ht hρ hδ hδ1 m⟩

end Chain

end OpenTheory.Theorems.Bridge.EndToEndChain
