import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Task
import Assumptions.Learner.Objective
import Problems.BridgeContract
import Problems.Dominance
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Transfer of Guarantees to Metric Neighborhoods (`Theorems/Bridge/Transfer.lean`)

Layer 5 (`Theorems.Bridge.Transfer`) upgrades legacy `Bridge/Transfer.lean` and folds the
dataset-TV/IPM and coupled-product transfer theorems from legacy
`Bridge/Generative/CoreBridgeManifest.lean` and `Bridge/Generative/Rules.lean` directly onto the
Layer 2–4 spine (`Objects.Setup`, `Objects.Derived.realRisk`, `Objects.Metrics.{kernelTaskDist,
taskDist, tvDist, ipmDist, datasetTV}`, `Assumptions.Lattice.{NearTask, KernelTaskIn, NearDetTask,
TaskIn}`, `Problems.NearTransferContract`, `Problems.TheoremFamily`, and `Problems.Dominates`):

1. **Noisy Markov-Kernel Fixed-Parameter Risk Transfer** (`abs_realRisk_sub_le_kernelTaskDist`,
   `realRisk_le_of_nearTask`, `realRisk_le_compare_of_nearTask`, `holds_nearTask`,
   `holds_nearTask_compare`, and **`noisyFixedParamTransferContract`** inhabiting
   `Problems.NearTransferContract` with `TransferChannel.fixedParam` and explicit
   `ResidualAssumptions`).
2. **Deterministic-Task Fixed-Parameter Risk Transfer** (`realRisk_eq_integral`,
   `abs_realRisk_sub_le_taskDist`, `realRisk_le_of_nearDetTask`,
   `realRisk_le_compare_of_nearDetTask`, `holds_nearDetTask`, `holds_nearDetTask_compare`,
   **`detFixedParamTransferContract`**, non-vacuity witness `exampleSetup_mem`, and
   `near_lipschitz_transfer`).
3. **Kernel-Checked Intra-Bridge Dominance**: **`noisyTransfer_dominates_detProbTransfer`**
   proves in Lean's kernel via `Problems.Dominates` that noisy Markov-kernel transfer strictly
   generalizes deterministic-task transfer (under `[MeasurableEq Y]`).
4. **Dataset-Distribution & Coupled-Product Transfers**: `dataset_tv_event_transfer`,
   `dataset_tvDist_event_transfer`, `dataset_ipm_event_transfer`, `setup_sampling_event_transfer`,
   `setup_sampling_tvDist_transfer`, **`datasetEventTransferContract`**
   (`TransferChannel.datasetDistribution`), `coupled_union_bound`,
   `coupled_nearDetTask_conjunction_bound`, and lattice-inheritance rules.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open scoped ENNReal NNReal

namespace OpenTheory.Theorems.Bridge

/-! ## Helper: Real-Range Extraction from `Learner.Objective.BoundedBy` -/

/-- Any `EReal`-valued loss satisfying `Objective.BoundedBy (ENNReal.ofReal B)` (with `0 ≤ B`) has
its real projection in `[0, B]`. -/
theorem toReal_mem_Icc_of_boundedBy {O Y : Type*} {B : ℝ} (hB0 : 0 ≤ B) {loss : O → Y → EReal}
    (h : Objective.BoundedBy (ENNReal.ofReal B) loss) (o : O) (y : Y) :
    0 ≤ (loss o y).toReal ∧ (loss o y).toReal ≤ B := by
  have hfin := h.finiteValued ENNReal.ofReal_ne_top
  refine ⟨EReal.toReal_nonneg (h o y).1, ?_⟩
  have hle : (((loss o y).toReal : ℝ) : EReal) ≤ (B : EReal) := by
    rw [hfin.coe_toReal o y]
    have hcoe : ((ENNReal.ofReal B : ℝ≥0∞) : EReal) = (B : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hB0]
    rw [← hcoe]
    exact (h o y).2
  exact EReal.coe_le_coe_iff.mp hle

/-- Any `Objective.Bounded01` loss has its real projection in `[0, 1]`. -/
theorem toReal_mem_Icc_of_bounded01 {O Y : Type*} {loss : O → Y → EReal}
    (h : Objective.Bounded01 loss) (o : O) (y : Y) :
    0 ≤ (loss o y).toReal ∧ (loss o y).toReal ≤ 1 := by
  have hb : Objective.BoundedBy (ENNReal.ofReal 1) loss := by
    simpa only [ENNReal.ofReal_one] using h.boundedBy_one
  exact toReal_mem_Icc_of_boundedBy zero_le_one hb o y

/-! ## 1. Noisy Markov-Kernel Fixed-Parameter Risk Transfer -/

section NoisyTransfer

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- **Noisy Markov-kernel risk transfer.** Two setups with the same probability population, model,
and `[0, B]`-bounded loss have fixed-parameter real risks within `B · kernelTaskDist P κ κ'`. -/
theorem abs_realRisk_sub_le_kernelTaskDist
    (s s' : Setup X Y O Θ U T D)
    (hP : s'.world.population = s.world.population)
    (hm : s'.model = s.model) (hl : s'.loss = s.loss)
    [IsProbabilityMeasure s.world.population]
    [IsMarkovKernel s.world.task] [IsMarkovKernel s'.world.task]
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ o y, 0 ≤ (s.loss o y).toReal ∧ (s.loss o y).toReal ≤ B)
    {θ : Θ} (hℓ : Measurable (pointLossReal s θ)) :
    |realRisk s θ - realRisk s' θ| ≤
      B * (kernelTaskDist s.world.population s.world.task s'.world.task).toReal := by
  have hpointEq : pointLossReal s' θ = pointLossReal s θ := by
    funext z
    simp only [pointLossReal, pointLoss, hm, hl]
  have hlaw : dataLaw s = s.world.population ⊗ₘ s.world.task := rfl
  have hlaw' : dataLaw s' = s.world.population ⊗ₘ s'.world.task := by
    show s'.world.population ⊗ₘ s'.world.task = s.world.population ⊗ₘ s'.world.task
    rw [hP]
  change |∫ z, pointLossReal s θ z ∂(dataLaw s) - ∫ z, pointLossReal s' θ z ∂(dataLaw s')| ≤ _
  rw [hpointEq, hlaw, hlaw']
  exact abs_integral_sub_le_kernelTaskDist s.world.population s.world.task s'.world.task
    hB0 hℓ (fun z => hB (s.model θ z.1) z.2)

/-- Regularity region for noisy fixed-parameter risk transfer: probability population, Markov task
kernel, real loss values in `[0, B]`, and measurable pointwise real loss at `θ`. -/
def NoisyRiskRegular (B : ℝ) (θ : Θ) : Region X Y O Θ U T D :=
  {s | IsProbabilityMeasure s.world.population ∧ IsMarkovKernel s.world.task ∧
    (∀ o y, 0 ≤ (s.loss o y).toReal ∧ (s.loss o y).toReal ≤ B) ∧
    Measurable (pointLossReal s θ)}

/-- Every Markov retasking of `s` into the kernel class `K` gives `θ` real risk at most `b`. -/
def KernelRetaskBound (K : Set (Kernel X Y)) (θ : Θ) (b : ℝ) : Region X Y O Θ U T D :=
  {s | ∀ κ ∈ K, IsMarkovKernel κ → realRisk (s.withTask κ) θ ≤ b}

/-- Every Markov retasking of `s` into `K` makes `θ` beat `θ'` by `b`. -/
def KernelRetaskCompare (K : Set (Kernel X Y)) (θ θ' : Θ) (b : ℝ) : Region X Y O Θ U T D :=
  {s | ∀ κ ∈ K, IsMarkovKernel κ → realRisk (s.withTask κ) θ ≤ realRisk (s.withTask κ) θ' + b}

/-- A Markov retasking to `κ ∈ K` lies in `KernelTaskIn K`. -/
theorem withTask_mem_kernelTaskIn {K : Set (Kernel X Y)} (s : Setup X Y O Θ U T D)
    {κ : Kernel X Y} (hκ : κ ∈ K) :
    s.withTask κ ∈ (KernelTaskIn K : Region X Y O Θ U T D) :=
  hκ

/-- **Noisy fixed-parameter risk transfer (pointwise)**: if `s ∈ NearTask ε K` (`ε ≠ ⊤`),
every Markov kernel in `K` has risk at most `b` on `s`'s context, and `s ∈ NoisyRiskRegular B θ`,
then `realRisk s θ ≤ b + B * ε.toReal`. -/
theorem realRisk_le_of_nearTask {K : Set (Kernel X Y)}
    (hK : ∀ κ ∈ K, IsMarkovKernel κ) {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setup X Y O Θ U T D}
    (hs : s ∈ NearTask ε K) (hreg : s ∈ NoisyRiskRegular B θ)
    (h : s ∈ KernelRetaskBound K θ b) :
    realRisk s θ ≤ b + B * ε.toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (B + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hεε' : ε < ε + ENNReal.ofReal δ := ENNReal.lt_add_right hε (by simpa using hδ)
  have hε' : ε + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
  obtain ⟨hprob, hmarkov, hB, hℓ⟩ := hreg
  have hd : kernelDistToSet s.world.population s.world.task K < ε + ENNReal.ofReal δ :=
    lt_of_le_of_lt hs hεε'
  obtain ⟨κ, hκK, hκd⟩ := exists_kernelTaskDist_lt_of_kernelDistToSet_lt hd
  have hmarkov' : IsMarkovKernel κ := hK κ hκK
  have : IsMarkovKernel (s.withTask κ).world.task := hmarkov'
  have hclose := abs_realRisk_sub_le_kernelTaskDist s (s.withTask κ) rfl rfl rfl hB0 hB hℓ
  simp only [Setup.withTask_task] at hclose
  have hdist : (kernelTaskDist s.world.population s.world.task κ).toReal ≤ ε.toReal + δ := by
    rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hε ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono hε' hκd.le
  have hb := h κ hκK hmarkov'
  have hBδ : B * δ ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e1 := (abs_le.mp hclose).2
  have m1 := mul_le_mul_of_nonneg_left hdist hB0
  nlinarith

/-- **Noisy fixed-parameter risk comparison transfer (pointwise)** with price `2 * B * ε.toReal`. -/
theorem realRisk_le_compare_of_nearTask {K : Set (Kernel X Y)}
    (hK : ∀ κ ∈ K, IsMarkovKernel κ) {θ θ' : Θ} {b B : ℝ} (hB0 : 0 ≤ B)
    {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setup X Y O Θ U T D}
    (hs : s ∈ NearTask ε K) (hreg : s ∈ NoisyRiskRegular B θ)
    (hreg' : s ∈ NoisyRiskRegular B θ') (h : s ∈ KernelRetaskCompare K θ θ' b) :
    realRisk s θ ≤ realRisk s θ' + b + 2 * B * ε.toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (2 * B + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hεε' : ε < ε + ENNReal.ofReal δ := ENNReal.lt_add_right hε (by simpa using hδ)
  have hε' : ε + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
  obtain ⟨hprob, hmarkov, hB, hℓ⟩ := hreg
  obtain ⟨-, -, -, hℓ'⟩ := hreg'
  have hd : kernelDistToSet s.world.population s.world.task K < ε + ENNReal.ofReal δ :=
    lt_of_le_of_lt hs hεε'
  obtain ⟨κ, hκK, hκd⟩ := exists_kernelTaskDist_lt_of_kernelDistToSet_lt hd
  have hmarkov' : IsMarkovKernel κ := hK κ hκK
  have : IsMarkovKernel (s.withTask κ).world.task := hmarkov'
  have h1 := abs_realRisk_sub_le_kernelTaskDist s (s.withTask κ) rfl rfl rfl hB0 hB hℓ
  have h2 := abs_realRisk_sub_le_kernelTaskDist s (s.withTask κ) rfl rfl rfl hB0 hB hℓ'
  simp only [Setup.withTask_task] at h1 h2
  have hdist : (kernelTaskDist s.world.population s.world.task κ).toReal ≤ ε.toReal + δ := by
    rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hε ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono hε' hκd.le
  have hb := h κ hκK hmarkov'
  have hBδ : 2 * B * δ ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2).1
  have m1 := mul_le_mul_of_nonneg_left hdist hB0
  nlinarith

/-- **Region form of noisy fixed-parameter risk transfer.** -/
theorem holds_nearTask {K : Set (Kernel X Y)} (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (NearTask ε K ∩ NoisyRiskRegular B θ ∩ KernelRetaskBound K θ b :
        Region X Y O Θ U T D)
      (fun s => realRisk s θ ≤ b + B * ε.toReal) :=
  fun _ ⟨⟨hs, hreg⟩, h⟩ => realRisk_le_of_nearTask hK hB0 hε hs hreg h

/-- **Region form of noisy fixed-parameter comparison transfer.** -/
theorem holds_nearTask_compare {K : Set (Kernel X Y)} (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    {θ θ' : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (NearTask ε K ∩ NoisyRiskRegular B θ ∩ NoisyRiskRegular B θ' ∩
        KernelRetaskCompare K θ θ' b : Region X Y O Θ U T D)
      (fun s => realRisk s θ ≤ realRisk s θ' + b + 2 * B * ε.toReal) :=
  fun _ ⟨⟨⟨hs, hreg⟩, hreg'⟩, h⟩ => realRisk_le_compare_of_nearTask hK hB0 hε hs hreg hreg' h

/-- **`Problems.NearTransferContract` for noisy Markov-kernel fixed-parameter risk transfer**:
explicitly tagged `TransferChannel.fixedParam` with all unchecked residual regularity assumptions
carried visibly in `residual`. -/
def noisyFixedParamTransferContract
    (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (θ : Θ) (B : ℝ) (hB0 : 0 ≤ B) :
    NearTransferContract (Setup X Y O Θ U T D) where
  channel := .fixedParam
  exactRegion := KernelTaskIn K
  nearRegion := fun ε => NearTask ε K
  exact_subset_near_zero := kernelTaskIn_subset_nearTask_zero
  near_mono := fun _ _ hle => NearTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧ s'.model = s.model ∧ s'.loss = s.loss
  residual :=
    { labels :=
        [ "fixed-parameter-theta (not trained on task-dependent sample)",
          "probability-population",
          "markov-task-kernel",
          "bounded-loss-in-[0,B]",
          "measurable-pointLossReal" ]
      holds := fun s => s ∈ NoisyRiskRegular B θ }
  observable := fun s => realRisk s θ
  penalty := fun ε => B * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact =>
    realRisk_le_of_nearTask hK hB0 hε hs hreg fun κ hκK _ =>
      hexact (s.withTask κ) hκK ⟨rfl, rfl, rfl⟩

end NoisyTransfer

/-! ## 2. Deterministic-Task Fixed-Parameter Risk Transfer -/

section DeterministicTransfer

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- The real risk of a setup with noiseless task `f` is the Bochner integral of the pointwise real
loss against `f x` over `s.world.population`. -/
theorem realRisk_eq_integral (s : Setup X Y O Θ U T D) [SFinite s.world.population]
    {f : X → Y} (hκ : Task.Deterministic s.world.task f) {θ : Θ}
    (hℓ : Measurable (pointLossReal s θ)) :
    realRisk s θ = ∫ x, (s.loss (s.model θ x) (f x)).toReal ∂s.world.population :=
  hκ.integral_dataLaw_eq s.world hℓ

/-- **Deterministic risk transfer.** Two setups with the same finite population, model, and
`[0, B]`-bounded real loss, whose noiseless tasks `f` and `g` disagree on mass `taskDist P f g`,
have fixed-parameter real risks within `B · taskDist P f g`. -/
theorem abs_realRisk_sub_le_taskDist
    (s s' : Setup X Y O Θ U T D)
    (hP : s'.world.population = s.world.population)
    (hm : s'.model = s.model) (hl : s'.loss = s.loss)
    [IsFiniteMeasure s.world.population]
    {f g : X → Y} (hκ : Task.Deterministic s.world.task f)
    (hκ' : Task.Deterministic s'.world.task g)
    {B : ℝ} (hB : ∀ o y, 0 ≤ (s.loss o y).toReal ∧ (s.loss o y).toReal ≤ B)
    {θ : Θ} (hℓ : Measurable (pointLossReal s θ)) :
    |realRisk s θ - realRisk s' θ| ≤ B * (taskDist s.world.population f g).toReal := by
  have hf := hκ.measurable
  have hg := hκ'.measurable
  have hℓ' : Measurable (pointLossReal s' θ) := by
    have : pointLossReal s' θ = pointLossReal s θ := by
      funext z
      simp only [pointLossReal, pointLoss, hm, hl]
    rwa [this]
  have : IsFiniteMeasure s'.world.population := hP ▸ inferInstance
  rw [realRisk_eq_integral s hκ hℓ, realRisk_eq_integral s' hκ' hℓ', hP, hm, hl]
  set P := s.world.population
  set a : X → ℝ := fun x => (s.loss (s.model θ x) (f x)).toReal
  set b : X → ℝ := fun x => (s.loss (s.model θ x) (g x)).toReal
  set diffSet : Set X := {x | f x ≠ g x}
  by_cases hX : Nonempty X
  swap
  · have : IsEmpty X := not_nonempty_iff.mp hX
    simp [Measure.eq_zero_of_isEmpty P, taskDist]
  obtain ⟨x₀⟩ := hX
  have hB0 : 0 ≤ B := (hB (s.model θ x₀) (f x₀)).1.trans (hB _ _).2
  have ha : Measurable a := hℓ.comp (measurable_id.prodMk hf)
  have hb : Measurable b := hℓ.comp (measurable_id.prodMk hg)
  have ia : Integrable a P := Integrable.of_mem_Icc 0 B ha.aemeasurable
    (Filter.Eventually.of_forall fun x => hB _ _)
  have ib : Integrable b P := Integrable.of_mem_Icc 0 B hb.aemeasurable
    (Filter.Eventually.of_forall fun x => hB _ _)
  have hpoint : ∀ x, ENNReal.ofReal |a x - b x| ≤ diffSet.indicator (fun _ => ENNReal.ofReal B) x := by
    intro x
    by_cases hx : f x = g x
    · have : x ∉ diffSet := by simp [diffSet, hx]
      simp [a, b, hx, this]
    · have : x ∈ diffSet := hx
      rw [Set.indicator_of_mem this]
      refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩) <;>
        linarith [hB (s.model θ x) (f x), hB (s.model θ x) (g x)]
  calc |∫ x, a x ∂P - ∫ x, b x ∂P|
      = ‖∫ x, (a x - b x) ∂P‖ := by rw [integral_sub ia ib, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖a x - b x‖ ∂P := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ENNReal.ofReal |a x - b x| ∂P).toReal := by
        simp only [Real.norm_eq_abs]
        exact integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x => abs_nonneg _)
          (continuous_abs.measurable.comp (ha.sub hb)).aestronglyMeasurable
    _ ≤ (ENNReal.ofReal B * P diffSet).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ((lintegral_mono hpoint).trans (lintegral_indicator_const_le diffSet _))
    _ = B * (taskDist P f g).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]
        rfl

/-- Regularity region for deterministic fixed-parameter risk transfer. -/
def DetRiskRegular (B : ℝ) (θ : Θ) : Region X Y O Θ U T D :=
  {s | IsFiniteMeasure s.world.population ∧
    (∀ o y, 0 ≤ (s.loss o y).toReal ∧ (s.loss o y).toReal ≤ B) ∧
    Measurable (pointLossReal s θ)}

/-- Retask a setup to the deterministic target `g`. -/
def retaskDet (s : Setup X Y O Θ U T D) {g : X → Y} (hg : Measurable g) :
    Setup X Y O Θ U T D :=
  s.withTask (Kernel.deterministic g hg)

/-- Every measurable deterministic retasking of `s` into `Tset` gives `θ` real risk at most `b`. -/
def DetRetaskBound (Tset : Set (X → Y)) (θ : Θ) (b : ℝ) : Region X Y O Θ U T D :=
  {s | ∀ g ∈ Tset, ∀ hg : Measurable g, realRisk (retaskDet s hg) θ ≤ b}

/-- Every measurable deterministic retasking of `s` into `Tset` makes `θ` beat `θ'` by `b`. -/
def DetRetaskCompare (Tset : Set (X → Y)) (θ θ' : Θ) (b : ℝ) : Region X Y O Θ U T D :=
  {s | ∀ g ∈ Tset, ∀ hg : Measurable g,
    realRisk (retaskDet s hg) θ ≤ realRisk (retaskDet s hg) θ' + b}

@[simp] theorem retaskDet_population (s : Setup X Y O Θ U T D) {g : X → Y} (hg : Measurable g) :
    (retaskDet s hg).world.population = s.world.population := rfl

@[simp] theorem retaskDet_pointLossReal (s : Setup X Y O Θ U T D) {g : X → Y} (hg : Measurable g) :
    pointLossReal (retaskDet s hg) = pointLossReal s := rfl

theorem retaskDet_mem_taskIn {Tset : Set (X → Y)} (s : Setup X Y O Θ U T D) {g : X → Y}
    (hgT : g ∈ Tset) (hg : Measurable g) :
    retaskDet s hg ∈ (TaskIn Tset : Region X Y O Θ U T D) :=
  ⟨g, hgT, fun x => Kernel.deterministic_apply hg x⟩

theorem mem_detRetaskBound_of_holds {Tset : Set (X → Y)} {θ : Θ} {b : ℝ}
    {R : Region X Y O Θ U T D} (h : Holds R fun s => realRisk s θ ≤ b)
    {s : Setup X Y O Θ U T D} (hR : ∀ g ∈ Tset, ∀ hg : Measurable g, retaskDet s hg ∈ R) :
    s ∈ DetRetaskBound Tset θ b :=
  fun g hgT hg => h _ (hR g hgT hg)

/-- From a setup near `Tset`, obtain a retasked setup in `TaskIn Tset` whose risk is within
`B * ε'.toReal` for any finite `ε' > ε`. -/
theorem exists_retaskDet_near {Tset : Set (X → Y)} (hT : ∀ g ∈ Tset, Measurable g) {ε ε' : ℝ≥0∞}
    (hεε' : ε < ε') (hε' : ε' ≠ ⊤) {B : ℝ} (hB0 : 0 ≤ B) {θ : Θ} {s : Setup X Y O Θ U T D}
    (hs : s ∈ NearDetTask ε Tset) (hreg : s ∈ DetRiskRegular B θ) :
    ∃ s' ∈ (TaskIn Tset : Region X Y O Θ U T D),
      s'.world.population = s.world.population ∧ s'.model = s.model ∧ s'.loss = s.loss ∧
      |realRisk s θ - realRisk s' θ| ≤ B * ε'.toReal := by
  obtain ⟨f, hκ, hd⟩ := hs
  obtain ⟨hfin, hB, hℓ⟩ := hreg
  obtain ⟨g, hgT, hfg⟩ := exists_taskDist_lt_of_distToSet_lt (hd.trans_lt hεε')
  refine ⟨retaskDet s (hT g hgT), retaskDet_mem_taskIn s hgT (hT g hgT), rfl, rfl, rfl, ?_⟩
  calc |realRisk s θ - realRisk (retaskDet s (hT g hgT)) θ|
      ≤ B * (taskDist s.world.population f g).toReal :=
        abs_realRisk_sub_le_taskDist s (retaskDet s (hT g hgT)) rfl rfl rfl hκ
          (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ
    _ ≤ B * ε'.toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hε' hfg.le) hB0

/-- **Deterministic fixed-parameter risk transfer (pointwise).** -/
theorem realRisk_le_of_nearDetTask {Tset : Set (X → Y)} (hT : ∀ g ∈ Tset, Measurable g)
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setup X Y O Θ U T D}
    (hs : s ∈ NearDetTask ε Tset) (hreg : s ∈ DetRiskRegular B θ)
    (h : s ∈ DetRetaskBound Tset θ b) :
    realRisk s θ ≤ b + B * ε.toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (B + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hεε' : ε < ε + ENNReal.ofReal δ := ENNReal.lt_add_right hε (by simpa using hδ)
  have hε' : ε + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
  obtain ⟨f, hκ, hd⟩ := hs
  obtain ⟨hfin, hB, hℓ⟩ := hreg
  obtain ⟨g, hgT, hfg⟩ := exists_taskDist_lt_of_distToSet_lt (hd.trans_lt hεε')
  have hclose := abs_realRisk_sub_le_taskDist s (retaskDet s (hT g hgT)) rfl rfl rfl hκ
    (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ
  have hdist : (taskDist s.world.population f g).toReal ≤ ε.toReal + δ := by
    rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hε ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono hε' hfg.le
  have hb := h g hgT (hT g hgT)
  have hBδ : B * δ ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e1 := (abs_le.mp hclose).2
  have m1 := mul_le_mul_of_nonneg_left hdist hB0
  nlinarith

/-- **Deterministic fixed-parameter comparison transfer (pointwise)** with price `2 * B * ε.toReal`. -/
theorem realRisk_le_compare_of_nearDetTask {Tset : Set (X → Y)} (hT : ∀ g ∈ Tset, Measurable g)
    {θ θ' : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setup X Y O Θ U T D}
    (hs : s ∈ NearDetTask ε Tset) (hreg : s ∈ DetRiskRegular B θ)
    (hreg' : s ∈ DetRiskRegular B θ') (h : s ∈ DetRetaskCompare Tset θ θ' b) :
    realRisk s θ ≤ realRisk s θ' + b + 2 * B * ε.toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (2 * B + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hεε' : ε < ε + ENNReal.ofReal δ := ENNReal.lt_add_right hε (by simpa using hδ)
  have hε' : ε + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
  obtain ⟨f, hκ, hd⟩ := hs
  obtain ⟨hfin, hB, hℓ⟩ := hreg
  obtain ⟨-, -, hℓ'⟩ := hreg'
  obtain ⟨g, hgT, hfg⟩ := exists_taskDist_lt_of_distToSet_lt (hd.trans_lt hεε')
  set s' := retaskDet s (hT g hgT)
  have hdist : (taskDist s.world.population f g).toReal ≤ ε.toReal + δ := by
    rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hε ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono hε' hfg.le
  have h1 := abs_realRisk_sub_le_taskDist s s' rfl rfl rfl hκ
    (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ
  have h2 := abs_realRisk_sub_le_taskDist s s' rfl rfl rfl hκ
    (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ'
  have hb := h g hgT (hT g hgT)
  have hBδ : 2 * B * δ ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2).1
  have m1 := mul_le_mul_of_nonneg_left hdist hB0
  nlinarith

/-- **Region form of deterministic fixed-parameter risk transfer.** -/
theorem holds_nearDetTask {Tset : Set (X → Y)} (hT : ∀ g ∈ Tset, Measurable g)
    {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (NearDetTask ε Tset ∩ DetRiskRegular B θ ∩ DetRetaskBound Tset θ b :
        Region X Y O Θ U T D)
      (fun s => realRisk s θ ≤ b + B * ε.toReal) :=
  fun _ ⟨⟨hs, hreg⟩, h⟩ => realRisk_le_of_nearDetTask hT hB0 hε hs hreg h

/-- **Region form of deterministic fixed-parameter comparison transfer.** -/
theorem holds_nearDetTask_compare {Tset : Set (X → Y)} (hT : ∀ g ∈ Tset, Measurable g)
    {θ θ' : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (NearDetTask ε Tset ∩ DetRiskRegular B θ ∩ DetRiskRegular B θ' ∩
        DetRetaskCompare Tset θ θ' b : Region X Y O Θ U T D)
      (fun s => realRisk s θ ≤ realRisk s θ' + b + 2 * B * ε.toReal) :=
  fun _ ⟨⟨⟨hs, hreg⟩, hreg'⟩, h⟩ => realRisk_le_compare_of_nearDetTask hT hB0 hε hs hreg hreg' h

/-- **`Problems.NearTransferContract` for deterministic-task fixed-parameter risk transfer**:
explicitly tagged `TransferChannel.fixedParam` with explicit residual assumptions. -/
def detFixedParamTransferContract
    (Tset : Set (X → Y)) (hT : ∀ g ∈ Tset, Measurable g)
    (θ : Θ) (B : ℝ) (hB0 : 0 ≤ B) :
    NearTransferContract (Setup X Y O Θ U T D) where
  channel := .fixedParam
  exactRegion := TaskIn Tset
  nearRegion := fun ε => NearDetTask ε Tset
  exact_subset_near_zero := taskIn_subset_nearDetTask_zero
  near_mono := fun _ _ hle => NearDetTask.mono hle
  sameContext := fun s s' =>
    s'.world.population = s.world.population ∧ s'.model = s.model ∧ s'.loss = s.loss
  residual :=
    { labels :=
        [ "fixed-parameter-theta (not trained on task-dependent sample)",
          "finite-population",
          "bounded-loss-in-[0,B]",
          "measurable-pointLossReal" ]
      holds := fun s => s ∈ DetRiskRegular B θ }
  observable := fun s => realRisk s θ
  penalty := fun ε => B * ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε s b hs hreg hexact =>
    realRisk_le_of_nearDetTask hT hB0 hε hs hreg fun g hgT hg =>
      hexact (retaskDet s hg) (retaskDet_mem_taskIn s hgT hg) ⟨rfl, rfl, rfl⟩

/-- End-to-end fixed-parameter Lipschitz transfer on any pseudometric space with Borel σ-algebra
(upgrading legacy `bridge_near_lipschitz_transfer`). -/
theorem near_lipschitz_transfer
    {X O Θ U T D : Type*} [Zero T]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace U] [MeasurableSpace D]
    (L : ℝ≥0) {θ : Θ} {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (NearDetTask ε {g : X → ℝ | Task.Lipschitz L g} ∩ DetRiskRegular B θ ∩
        DetRetaskBound {g : X → ℝ | Task.Lipschitz L g} θ b :
        Region X ℝ O Θ U T D)
      (fun s => realRisk s θ ≤ b + B * ε.toReal) :=
  holds_nearDetTask (fun _ hg => hg.continuous.measurable) hB0 hε

end DeterministicTransfer

/-! ## 3. `TheoremFamily` Exports and Kernel-Checked Noisy ⪰ Deterministic Dominance -/

section Dominance

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Shared guarantee signature for fixed-parameter risk sensitivity transfer. -/
def fixedParamTransferSignature : GuaranteeSignature where
  observable := .populationRisk
  operator := .sensitivityShift
  quantifier := .deterministic
  modality := .upper

/-- `TheoremFamily` for noisy Markov-kernel fixed-parameter risk transfer. -/
def noisyTransfer_theoremFamily (K : Set (Kernel X Y)) (hK : ∀ κ ∈ K, IsMarkovKernel κ)
    (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (Setup X Y O Θ U T D) where
  region := NearTask ε K ∩ NoisyRiskRegular B θ ∩ KernelRetaskBound K θ b
  conclusion := fun s => realRisk s θ ≤ b + B * ε.toReal
  family := .bridge
  signature := fixedParamTransferSignature
  proved := holds_nearTask hK hB0 hε

/-- `TheoremFamily` for deterministic fixed-parameter risk transfer on probability populations. -/
def detProbTransfer_theoremFamily (Tset : Set (X → Y)) (hT : ∀ g ∈ Tset, Measurable g)
    (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    TheoremFamily (Setup X Y O Θ U T D) where
  region := NearDetTask ε Tset ∩ Region.ofPopulation IsProbabilityMeasure ∩
    DetRiskRegular B θ ∩ DetRetaskBound Tset θ b
  conclusion := fun s => realRisk s θ ≤ b + B * ε.toReal
  family := .bridge
  signature := fixedParamTransferSignature
  proved := fun _ hs =>
    realRisk_le_of_nearDetTask hT hB0 hε hs.1.1.1 hs.1.2 hs.2

/-- Deterministic kernels corresponding to a set of functions `Tset`. -/
def detKernelSet (Tset : Set (X → Y)) : Set (Kernel X Y) :=
  {κ : Kernel X Y | ∃ g ∈ Tset, ∀ x, κ x = Measure.dirac (g x)}

theorem isMarkovKernel_of_mem_detKernelSet {Tset : Set (X → Y)} {κ : Kernel X Y}
    (h : κ ∈ detKernelSet Tset) : IsMarkovKernel κ := by
  obtain ⟨g, -, hg⟩ := h
  exact Task.Deterministic.isMarkovKernel hg

/-- **Kernel-checked Intra-Bridge Dominance (`Noisy ⪰ Deterministic`)**:
Under `[MeasurableEq Y]` and measurable `Tset`, the noisy Markov-kernel risk transfer theorem
family (`noisyTransfer_theoremFamily`) formally dominates the deterministic fixed-parameter
transfer family (`detProbTransfer_theoremFamily`) under `Problems.Dominates`. -/
theorem noisyTransfer_dominates_detProbTransfer [MeasurableEq Y]
    (Tset : Set (X → Y)) (hT : ∀ g ∈ Tset, Measurable g)
    (θ : Θ) (b B : ℝ) (hB0 : 0 ≤ B) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) :
    Dominates
      (noisyTransfer_theoremFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (T := T) (D := D)
        (detKernelSet Tset) (fun _ h => isMarkovKernel_of_mem_detKernelSet h)
        θ b B hB0 ε hε).toClaimSpec
      (detProbTransfer_theoremFamily (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (T := T) (D := D)
        Tset hT θ b B hB0 ε hε).toClaimSpec := by
  refine ⟨?_, fun _ _ h => h⟩
  intro s hs
  rcases hs with ⟨⟨⟨hnear, hprob⟩, hreg⟩, hretask⟩
  have hnearKernel : s ∈ NearTask ε (detKernelSet Tset) :=
    nearDetTask_subset_nearTask_of_measurable hT ε hnear
  obtain ⟨f, hfdet, -⟩ := hnear
  have hmarkov : IsMarkovKernel s.world.task := Task.Deterministic.isMarkovKernel hfdet
  have hnoisyReg : s ∈ NoisyRiskRegular B θ := ⟨hprob, hmarkov, hreg.2.1, hreg.2.2⟩
  have hkernelRetask : s ∈ KernelRetaskBound (detKernelSet Tset) θ b := by
    intro κ hκ _
    obtain ⟨g, hgT, hgdet⟩ := hκ
    have hκeq : κ = Kernel.deterministic g (hT g hgT) :=
      Task.Deterministic.eq_deterministic hgdet
    have hset : s.withTask κ = retaskDet s (hT g hgT) := by
      unfold retaskDet
      rw [hκeq]
    rw [hset]
    exact hretask g hgT (hT g hgT)
  exact ⟨⟨hnearKernel, hnoisyReg⟩, hkernelRetask⟩

end Dominance

/-! ## 4. Non-Vacuity Witness Outside Exact `TaskIn` -/

section NonVacuity

/-- The `0`–`1` loss on bits in `EReal`. -/
def exampleBitLoss (o y : Bool) : EReal :=
  ((if o = y then (0 : ℝ) else 1 : ℝ) : EReal)

theorem exampleBitLoss_toReal_mem (o y : Bool) :
    0 ≤ (exampleBitLoss o y).toReal ∧ (exampleBitLoss o y).toReal ≤ 1 := by
  unfold exampleBitLoss
  rw [EReal.toReal_coe]
  split_ifs <;> norm_num

@[simp] theorem exampleBitLoss_self_toReal (o : Bool) : (exampleBitLoss o o).toReal = 0 := by
  simp [exampleBitLoss]

/-- Concrete `BatchSetup` witnessing that `NearDetTask 0 {id} ∩ DetRiskRegular 1 () ∩
DetRetaskBound {id} () 0` is inhabited outside `TaskIn {id}`. -/
def exampleSetup : BatchSetup Bool Bool Bool Unit Unit 0 where
  world :=
    { population := Measure.dirac true
      task := Kernel.deterministic (fun _ => true) measurable_const }
  sampling := Measure.dirac Fin.elim0
  model := fun _ x => x
  algorithm :=
    (Objects.Optimizer.DiscreteAlgorithm.mk (Measure.dirac ())
      (fun _ _ _ => Measure.dirac ()) id).toAlgorithm
  loss := exampleBitLoss

theorem exampleSetup_pointLossReal_measurable : Measurable (pointLossReal exampleSetup ()) :=
  measurable_of_countable _

theorem exampleSetup_nearDetTask :
    exampleSetup ∈ (NearDetTask 0 {id} : BatchRegion Bool Bool Bool Unit Unit 0) := by
  refine ⟨fun _ => true, fun x => Kernel.deterministic_apply measurable_const x, ?_⟩
  refine (distToSet_le (Set.mem_singleton id)).trans (le_of_eq ?_)
  show (Measure.dirac true) {x : Bool | true ≠ id x} = 0
  rw [Measure.dirac_apply]
  simp

theorem exampleSetup_detRiskRegular :
    exampleSetup ∈ (DetRiskRegular 1 () : BatchRegion Bool Bool Bool Unit Unit 0) :=
  ⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac true)), exampleBitLoss_toReal_mem,
    exampleSetup_pointLossReal_measurable⟩

theorem exampleSetup_detRetaskBound :
    exampleSetup ∈ (DetRetaskBound {id} () 0 : BatchRegion Bool Bool Bool Unit Unit 0) := by
  rintro _ rfl hg
  have hpop : (retaskDet exampleSetup hg).world.population = Measure.dirac true := rfl
  have : IsFiniteMeasure (retaskDet exampleSetup hg).world.population := by
    rw [hpop]; infer_instance
  have hℓ : Measurable (pointLossReal (retaskDet exampleSetup hg) ()) := by
    rw [retaskDet_pointLossReal]; exact exampleSetup_pointLossReal_measurable
  rw [realRisk_eq_integral (retaskDet exampleSetup hg) (f := id)
    (fun x => Kernel.deterministic_apply hg x) hℓ, hpop, integral_dirac]
  show (exampleBitLoss true true).toReal ≤ 0
  simp

theorem exampleSetup_not_taskIn :
    exampleSetup ∉ (TaskIn {id} : BatchRegion Bool Bool Bool Unit Unit 0) := by
  rintro ⟨_, rfl, hg⟩
  have h1 : Measure.dirac true = Measure.dirac false := hg false
  have := congrArg (fun μ : Measure Bool => μ {false}) h1
  simp at this

/-- Tier-A non-vacuity witness: `exampleSetup` satisfies all transfer hypotheses while lying
strictly outside the exact region `TaskIn {id}`. -/
theorem exampleSetup_mem :
    exampleSetup ∈ (NearDetTask 0 {id} ∩ DetRiskRegular 1 () ∩ DetRetaskBound {id} () 0 :
      BatchRegion Bool Bool Bool Unit Unit 0) ∧
    exampleSetup ∉ (TaskIn {id} : BatchRegion Bool Bool Bool Unit Unit 0) :=
  ⟨⟨⟨exampleSetup_nearDetTask, exampleSetup_detRiskRegular⟩, exampleSetup_detRetaskBound⟩,
    exampleSetup_not_taskIn⟩

end NonVacuity

/-! ## 5. Dataset-Distribution, Sampling, Coupled-Product & Lattice Transfers -/

section DatasetAndCoupledTransfer

/-- Dataset event transfer between finite dataset measures `S₁, S₂` under a pointwise event gap. -/
theorem dataset_tv_event_transfer
    {D : Type*} [MeasurableSpace D]
    {S₁ S₂ : Measure D} [IsFiniteMeasure S₁] [IsFiniteMeasure S₂]
    {E : Set D} {δ ε : ℝ≥0∞}
    (hS₁ : S₁ E ≤ δ)
    (htv : ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| ≤ ε) :
    S₂ E ≤ δ + ε := by
  have hfin₁ : S₁ E ≠ ⊤ := measure_ne_top S₁ E
  have hfin₂ : S₂ E ≠ ⊤ := measure_ne_top S₂ E
  have hreal : (S₂ E).toReal ≤ (S₁ E).toReal + |(S₁ E).toReal - (S₂ E).toReal| := by
    have hsub : (S₂ E).toReal - (S₁ E).toReal ≤ |(S₁ E).toReal - (S₂ E).toReal| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  calc S₂ E
      = ENNReal.ofReal (S₂ E).toReal := (ENNReal.ofReal_toReal hfin₂).symm
    _ ≤ ENNReal.ofReal ((S₁ E).toReal + |(S₁ E).toReal - (S₂ E).toReal|) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (S₁ E).toReal + ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)
    _ = S₁ E + ENNReal.ofReal |(S₁ E).toReal - (S₂ E).toReal| := by
        rw [ENNReal.ofReal_toReal hfin₁]
    _ ≤ δ + ε := add_le_add hS₁ htv

/-- Dataset event transfer directly from `Objects.Metrics.datasetTV S₁ S₂ ≤ ε`. -/
theorem dataset_tvDist_event_transfer
    {D : Type*} [MeasurableSpace D]
    {S₁ S₂ : Measure D} [IsFiniteMeasure S₁] [IsFiniteMeasure S₂]
    {E : Set D} (hE : MeasurableSet E) {δ ε : ℝ≥0∞}
    (hS₁ : S₁ E ≤ δ) (htv : datasetTV S₁ S₂ ≤ ε) :
    S₂ E ≤ δ + ε :=
  dataset_tv_event_transfer hS₁
    ((OpenTheory.Probability.abs_measure_real_sub_le_tvDist S₁ S₂ hE).trans htv)

/-- Dataset-IPM event transfer when `E.indicator 1 ∈ 𝒯.tests`. -/
theorem dataset_ipm_event_transfer
    {D : Type*} [MeasurableSpace D]
    {𝒯 : TestClass D} {S₁ S₂ : Measure D} [IsFiniteMeasure S₁] [IsFiniteMeasure S₂]
    {E : Set D} (hE : MeasurableSet E)
    (hmem : E.indicator (1 : D → ℝ) ∈ 𝒯.tests)
    {δ : ℝ≥0∞} (hS₁ : S₁ E ≤ δ) :
    S₂ E ≤ δ + ipmDist 𝒯 S₁ S₂ := by
  refine dataset_tv_event_transfer hS₁ ?_
  have h1 : ∫ d, E.indicator (1 : D → ℝ) d ∂S₁ = (S₁ E).toReal := integral_indicator_one hE
  have h2 : ∫ d, E.indicator (1 : D → ℝ) d ∂S₂ = (S₂ E).toReal := integral_indicator_one hE
  rw [← h1, ← h2]
  exact abs_integral_sub_le_ipmDist hmem S₁ S₂

/-- `Objects.Setup`-level sampling-measure event transfer (upgrading legacy
`bridge_setting_sampling_transfer`). -/
theorem setup_sampling_event_transfer
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {s₁ s₂ : Setup X Y O Θ U T D}
    [IsFiniteMeasure s₁.sampling] [IsFiniteMeasure s₂.sampling]
    {E : Set D} {δ ε : ℝ≥0∞}
    (hS₁ : s₁.sampling E ≤ δ)
    (htv : ENNReal.ofReal |(s₁.sampling E).toReal - (s₂.sampling E).toReal| ≤ ε) :
    s₂.sampling E ≤ δ + ε :=
  dataset_tv_event_transfer hS₁ htv

/-- `Objects.Setup`-level sampling transfer directly under `Metrics.datasetTV`. -/
theorem setup_sampling_tvDist_transfer
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {s₁ s₂ : Setup X Y O Θ U T D}
    [IsFiniteMeasure s₁.sampling] [IsFiniteMeasure s₂.sampling]
    {E : Set D} (hE : MeasurableSet E) {δ ε : ℝ≥0∞}
    (hS₁ : s₁.sampling E ≤ δ) (htv : datasetTV s₁.sampling s₂.sampling ≤ ε) :
    s₂.sampling E ≤ δ + ε :=
  dataset_tvDist_event_transfer hE hS₁ htv

/-- **`Problems.NearTransferContract` for dataset-distribution event transfer**:
explicitly tagged `TransferChannel.datasetDistribution`. -/
def datasetEventTransferContract {D : Type*} [MeasurableSpace D]
    (𝒲 : Set (Measure D)) (E : Set D) (hE : MeasurableSet E) :
    NearTransferContract (Measure D) where
  channel := .datasetDistribution
  exactRegion := 𝒲
  nearRegion := fun ε => {S | ⨅ S' ∈ 𝒲, datasetTV S S' ≤ ε}
  exact_subset_near_zero := fun S hS => by
    have hle : (⨅ S' ∈ 𝒲, datasetTV S S') ≤ datasetTV S S := biInf_le _ hS
    simpa [datasetTV] using hle
  near_mono := fun _ _ hle _ hs => hs.trans hle
  sameContext := fun _ _ => True
  residual :=
    { labels := ["finite-dataset-measure", "measurable-event-E"]
      holds := fun S => IsFiniteMeasure S }
  observable := fun S => (S E).toReal
  penalty := fun ε => ε.toReal
  penalty_zero := by simp
  transfer_sound := fun ε hε S b hs _ hexact => by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hεε' : ε < ε + ENNReal.ofReal η := ENNReal.lt_add_right hε (by simpa using hη)
    have hε' : ε + ENNReal.ofReal η ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
    have hlt : (⨅ S' ∈ 𝒲, datasetTV S S') < ε + ENNReal.ofReal η := lt_of_le_of_lt hs hεε'
    obtain ⟨S', hS'W, htv⟩ := by simpa [iInf_lt_iff] using hlt
    have hS'b : (S' E).toReal ≤ b := hexact S' hS'W trivial
    have htv_real : |(S E).toReal - (S' E).toReal| ≤ ε.toReal + η := by
      have h1 := OpenTheory.Probability.abs_measure_real_sub_le_tvDist S S' hE
      have h2 : ENNReal.ofReal |(S E).toReal - (S' E).toReal| ≤ ε + ENNReal.ofReal η :=
        h1.trans htv.le
      have h3 := ENNReal.toReal_mono hε' h2
      rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_add hε ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hη.le] at h3
      exact h3
    have hsub := (abs_le.mp htv_real).2
    linarith

/-- Coupled probability-space union bound combining independent localization and training events. -/
theorem coupled_union_bound
    {Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    {μ_loc : Measure Ω_loc} {μ_train : Measure Ω_train}
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {Bad_loc : Set Ω_loc} {Bad_train : Set Ω_train}
    {Bad_e2e : Set (Ω_loc × Ω_train)}
    {δ_loc δ_train : ℝ≥0∞}
    (hloc : μ_loc Bad_loc ≤ δ_loc)
    (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train := by
  calc (μ_loc.prod μ_train) Bad_e2e
      ≤ (μ_loc.prod μ_train) ((Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :=
        measure_mono hcov
    _ ≤ (μ_loc.prod μ_train) (Bad_loc ×ˢ Set.univ) +
          (μ_loc.prod μ_train) (Set.univ ×ˢ Bad_train) :=
        measure_union_le _ _
    _ = μ_loc Bad_loc * μ_train Set.univ + μ_loc Set.univ * μ_train Bad_train := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = μ_loc Bad_loc + μ_train Bad_train := by
        rw [measure_univ, measure_univ, mul_one, one_mul]
    _ ≤ δ_loc + δ_train := add_le_add hloc htrain

/-- Conjunction precision on a coupled product space (`NearDetTask ε₁ T₁ ∩ NearDetTask ε₂ T₂`).
Note: this lands honestly in the intersection of neighborhoods, NOT in `NearDetTask ε (T₁ ∩ T₂)`
(which requires an explicit `Assumptions.Lattice.MetricRegularity` hypothesis). -/
theorem coupled_nearDetTask_conjunction_bound
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Acc₁ : Ω₁ → Prop} {Acc₂ : Ω₂ → Prop}
    {s : Setup X Y O Θ U T D} {T₁ T₂ : Set (X → Y)} {ε₁ ε₂ δ₁ δ₂ : ℝ≥0∞}
    (h₁ : μ₁ {ω₁ | Acc₁ ω₁ ∧ s ∉ (NearDetTask ε₁ T₁ : Region X Y O Θ U T D)} ≤ δ₁)
    (h₂ : μ₂ {ω₂ | Acc₂ ω₂ ∧ s ∉ (NearDetTask ε₂ T₂ : Region X Y O Θ U T D)} ≤ δ₂) :
    (μ₁.prod μ₂)
      {p | Acc₁ p.1 ∧ Acc₂ p.2 ∧
        s ∉ ((NearDetTask ε₁ T₁ : Region X Y O Θ U T D) ∩
             (NearDetTask ε₂ T₂ : Region X Y O Θ U T D))} ≤
      δ₁ + δ₂ := by
  refine coupled_union_bound h₁ h₂ ?_
  rintro ⟨ω₁, ω₂⟩ ⟨hacc₁, hacc₂, hnot⟩
  by_cases hs₁ : s ∈ (NearDetTask ε₁ T₁ : Region X Y O Θ U T D)
  · right
    refine ⟨trivial, hacc₂, ?_⟩
    intro hs₂
    exact hnot ⟨hs₁, hs₂⟩
  · left
    exact ⟨⟨hacc₁, hs₁⟩, trivial⟩

/-- Lattice inheritance for `NearDetTask` regions (`T₁ ⊆ T₂`, `ε₁ ≤ ε₂`). -/
theorem nearDetTask_lattice_inheritance
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {T₁ T₂ : Set (X → Y)} {ε₁ ε₂ : ℝ≥0∞}
    (hT : T₁ ⊆ T₂) (hε : ε₁ ≤ ε₂)
    {G : Setup X Y O Θ U T D → Prop}
    (hG : Holds (NearDetTask ε₂ T₂ : Region X Y O Θ U T D) G) :
    Holds (NearDetTask ε₁ T₁ : Region X Y O Θ U T D) G :=
  hG.mono ((NearDetTask.mono_set hT).trans (NearDetTask.mono hε))

/-- Lattice inheritance for noisy `NearTask` regions (`K₁ ⊆ K₂`, `ε₁ ≤ ε₂`). -/
theorem nearTask_lattice_inheritance
    {X Y O Θ U T D : Type*} [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]
    {K₁ K₂ : Set (Kernel X Y)} {ε₁ ε₂ : ℝ≥0∞}
    (hK : K₁ ⊆ K₂) (hε : ε₁ ≤ ε₂)
    {G : Setup X Y O Θ U T D → Prop}
    (hG : Holds (NearTask ε₂ K₂ : Region X Y O Θ U T D) G) :
    Holds (NearTask ε₁ K₁ : Region X Y O Θ U T D) G :=
  hG.mono ((NearTask.mono_set hK).trans (NearTask.mono hε))

end DatasetAndCoupledTransfer

end OpenTheory.Theorems.Bridge
