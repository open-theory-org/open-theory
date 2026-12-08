import Objects.Setup
import Objects.Derived
import Objects.Metrics
import Assumptions.Lattice
import Assumptions.World.Task
import Assumptions.World.Sampling
import Assumptions.Learner.Objective
import Foundations.Probability.TotalVariation
import Problems.Guarantees
import Problems.Dominance

/-!
# Fundamental Minimax Limits: TV Le Cam Two-Point Method & Extrapolation Lower Bound

Layer 5 (`Theorems.Limits.Minimax`) formalizes algorithm-independent minimax excess-risk lower
bounds on the unified `Objects.Setup X Y O Θ U T D` spine (polymorphic across discrete `ℕ` and
continuous `ℝ≥0` time domains and arbitrary data protocols `D`), targeting
`Problems.minimaxExcess`, `Problems.MinimaxExcess`, and `Problems.TheoremFamily`:

* `learningLaw_withAlgorithm_eq`: identical dataset laws induce identical `(dataset, params)`
  learning laws for every algorithm `A` and horizon `t`;
* `tvDist_learningLaw_withAlgorithm_le`: data-processing contraction of learning-law TV distance
  by dataset TV distance (`tvDist (learningLaw (s₁.withAlgorithm A) t) (learningLaw (s₂.withAlgorithm A) t) ≤ tvDist s₁.sampling s₂.sampling`);
* `minimaxExcess_ge_of_tvDist`: **quantitative TV Le Cam two-point minimax lower bound**
  `(Δ / 2) * (1 - tvDist s₁.sampling s₂.sampling) ≤ minimaxExcess R 𝒜 t` on ANY unified
  `Setup X Y O Θ U T D`;
* `minimaxExcess_ge_of_sampling_eq`: indistinguishable two-point specialization
  `Δ / 2 ≤ minimaxExcess R 𝒜 t` when `s₁.sampling = s₂.sampling`;
* `minimaxExcess_ge_extrapolation`: **no learner extrapolates beyond the training support** —
  under covariate-shifted noiseless `0-1` classification (`Sampling.Shifted`, `Task.Deterministic`,
  `Objective.ZeroOne`), two targets agreeing `Q`-almost everywhere force
  `taskDist s₁.world.population f₁ f₂ / 2 ≤ minimaxExcess R 𝒜 t`;
* `TheoremFamily` exports over region-algorithm-pair spaces together with kernel-checked
  dominance showing the TV Le Cam bound dominates the indistinguishable two-point bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open OpenTheory.Objects OpenTheory.Objects.Derived OpenTheory.Objects.Metrics
open OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice
open OpenTheory.Assumptions.World
open OpenTheory.Assumptions.Learner
open OpenTheory.Problems
open scoped ENNReal

namespace OpenTheory.Theorems.Limits.Minimax

variable {X Y O Θ U T D : Type*} [Zero T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-! ## Learning-Law Equality & Data Processing under Dataset TV -/

/-- The learning law depends on a `Setup` only through its dataset sampling law and algorithm. -/
theorem learningLaw_withAlgorithm_eq [MeasurableSpace Θ] {s₁ s₂ : Setup X Y O Θ U T D}
    (hS : s₁.sampling = s₂.sampling) (A : Algorithm T D U Θ) (t : T) :
    learningLaw (s₁.withAlgorithm A) t = learningLaw (s₂.withAlgorithm A) t := by
  unfold learningLaw Setup.withAlgorithm
  rw [hS]

/-- **Data processing for learning laws:** for any measurable Markov parameter-output kernel
`d ↦ A.paramLaw d t`, the TV distance between the joint `(dataset, params)` learning laws of
`s₁.withAlgorithm A` and `s₂.withAlgorithm A` is bounded by `tvDist s₁.sampling s₂.sampling`. -/
theorem tvDist_learningLaw_withAlgorithm_le [MeasurableSpace Θ]
    {s₁ s₂ : Setup X Y O Θ U T D}
    [IsProbabilityMeasure s₁.sampling] [IsProbabilityMeasure s₂.sampling]
    (A : Algorithm T D U Θ) (t : T)
    (hmeas : Measurable (fun d : D => A.paramLaw d t))
    (hprob : ∀ d : D, IsProbabilityMeasure (A.paramLaw d t)) :
    OpenTheory.Probability.tvDist
        (learningLaw (s₁.withAlgorithm A) t)
        (learningLaw (s₂.withAlgorithm A) t) ≤
      OpenTheory.Probability.tvDist s₁.sampling s₂.sampling := by
  let κp : Kernel D Θ := ⟨fun d => A.paramLaw d t, hmeas⟩
  have hmarkov_p : IsMarkovKernel κp := ⟨hprob⟩
  have hmeas_pair : Measurable (fun d : D => (A.paramLaw d t).map (Prod.mk d)) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have happly : (fun d : D => ((A.paramLaw d t).map (Prod.mk d)) E) =
        fun d : D => ∫⁻ θ, E.indicator (fun _ => (1 : ℝ≥0∞)) (d, θ) ∂(κp d) := by
      funext d
      rw [Measure.map_apply measurable_prodMk_left hE,
        ← lintegral_indicator_one (measurable_prodMk_left hE)]
      rfl
    rw [happly]
    have hind : Measurable (fun p : D × Θ => E.indicator (fun _ => (1 : ℝ≥0∞)) p) :=
      measurable_const.indicator hE
    exact hind.lintegral_kernel_prod_right' (κ := κp)
  let K : Kernel D (D × Θ) := ⟨fun d => (A.paramLaw d t).map (Prod.mk d), hmeas_pair⟩
  have hmarkov_K : IsMarkovKernel K := ⟨fun d => by
    have := hprob d
    refine ⟨?_⟩
    change ((A.paramLaw d t).map (Prod.mk d)) Set.univ = 1
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcomp₁ : learningLaw (s₁.withAlgorithm A) t = K ∘ₘ s₁.sampling := rfl
  have hcomp₂ : learningLaw (s₂.withAlgorithm A) t = K ∘ₘ s₂.sampling := rfl
  rw [hcomp₁, hcomp₂]
  exact OpenTheory.Probability.tvDist_comp_le s₁.sampling s₂.sampling K

/-! ## Quantitative TV Le Cam Two-Point Minimax Lower Bound -/

/-- **Quantitative TV Le Cam two-point minimax lower bound (unified `Setup`):**
for any two setups `s₁, s₂ ∈ R` with probability dataset laws whose `ℝ≥0∞` excess risks satisfy
`Δ ≤ ennExcessRisk s₁ θ + ennExcessRisk s₂ θ` at every `θ`, every algorithm class `𝒜` whose
algorithms yield measurable Markov parameter laws satisfies
`(Δ / 2) * (1 - tvDist s₁.sampling s₂.sampling) ≤ minimaxExcess R 𝒜 t`. -/
theorem minimaxExcess_ge_of_tvDist [MeasurableSpace O] [MeasurableSpace Θ]
    {R : Region X Y O Θ U T D} {𝒜 : Set (Algorithm T D U Θ)} (t : T)
    {s₁ s₂ : Setup X Y O Θ U T D} (h₁ : s₁ ∈ R) (h₂ : s₂ ∈ R)
    [IsProbabilityMeasure s₁.sampling] [IsProbabilityMeasure s₂.sampling]
    (hmeas₁ : Measurable (ennExcessRisk s₁)) (hmeas₂ : Measurable (ennExcessRisk s₂))
    {Δ : ℝ≥0∞} (hsep : ∀ θ, Δ ≤ ennExcessRisk s₁ θ + ennExcessRisk s₂ θ)
    (halg : ∀ A ∈ 𝒜, Measurable (fun d : D => A.paramLaw d t) ∧
      ∀ d : D, IsProbabilityMeasure (A.paramLaw d t)) :
    MinimaxExcess R 𝒜 t
      ((Δ / 2) * (1 - OpenTheory.Probability.tvDist s₁.sampling s₂.sampling)) := by
  unfold MinimaxExcess minimaxExcess
  refine le_iInf₂ fun A hA => ?_
  obtain ⟨hmeasA, hprobA⟩ := halg A hA
  set L₁ := learningLaw (s₁.withAlgorithm A) t
  set L₂ := learningLaw (s₂.withAlgorithm A) t
  set M := ⨆ s ∈ R, expectedExcess (s.withAlgorithm A) t
  have hprobL₁ : IsProbabilityMeasure L₁ := by
    have hK_meas : Measurable (fun d : D => (A.paramLaw d t).map (Prod.mk d)) := by
      let κp : Kernel D Θ := ⟨fun d => A.paramLaw d t, hmeasA⟩
      have : IsMarkovKernel κp := ⟨hprobA⟩
      refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
      have happly : (fun d : D => ((A.paramLaw d t).map (Prod.mk d)) E) =
          fun d : D => ∫⁻ θ, E.indicator (fun _ => (1 : ℝ≥0∞)) (d, θ) ∂(κp d) := by
        funext d
        rw [Measure.map_apply measurable_prodMk_left hE,
          ← lintegral_indicator_one (measurable_prodMk_left hE)]
        rfl
      rw [happly]
      exact (measurable_const.indicator hE).lintegral_kernel_prod_right' (κ := κp)
    refine ⟨?_⟩
    unfold L₁ learningLaw Setup.withAlgorithm
    rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
    have h1 : ∀ d : D, ((A.paramLaw d t).map (Prod.mk d)) Set.univ = 1 := fun d => by
      have := hprobA d
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    simp [h1]
  have hprobL₂ : IsProbabilityMeasure L₂ := by
    have hK_meas : Measurable (fun d : D => (A.paramLaw d t).map (Prod.mk d)) := by
      let κp : Kernel D Θ := ⟨fun d => A.paramLaw d t, hmeasA⟩
      have : IsMarkovKernel κp := ⟨hprobA⟩
      refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
      have happly : (fun d : D => ((A.paramLaw d t).map (Prod.mk d)) E) =
          fun d : D => ∫⁻ θ, E.indicator (fun _ => (1 : ℝ≥0∞)) (d, θ) ∂(κp d) := by
        funext d
        rw [Measure.map_apply measurable_prodMk_left hE,
          ← lintegral_indicator_one (measurable_prodMk_left hE)]
        rfl
      rw [happly]
      exact (measurable_const.indicator hE).lintegral_kernel_prod_right' (κ := κp)
    refine ⟨?_⟩
    unfold L₂ learningLaw Setup.withAlgorithm
    rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
    have h1 : ∀ d : D, ((A.paramLaw d t).map (Prod.mk d)) Set.univ = 1 := fun d => by
      have := hprobA d
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    simp [h1]
  have hE₁ : ∫⁻ p, ennExcessRisk s₁ p.2 ∂L₁ ≤ M := by
    dsimp only [M]
    exact le_iSup₂ (f := fun s (_ : s ∈ R) => expectedExcess (s.withAlgorithm A) t) s₁ h₁
  have hE₂ : ∫⁻ p, ennExcessRisk s₂ p.2 ∂L₂ ≤ M := by
    dsimp only [M]
    exact le_iSup₂ (f := fun s (_ : s ∈ R) => expectedExcess (s.withAlgorithm A) t) s₂ h₂
  have htv : OpenTheory.Probability.tvDist L₁ L₂ ≤
      OpenTheory.Probability.tvDist s₁.sampling s₂.sampling :=
    tvDist_learningLaw_withAlgorithm_le A t hmeasA hprobA
  have hsum : Δ * (1 - OpenTheory.Probability.tvDist L₁ L₂) ≤
      (∫⁻ p, ennExcessRisk s₁ p.2 ∂L₁) + (∫⁻ p, ennExcessRisk s₂ p.2 ∂L₂) :=
    OpenTheory.Probability.lintegral_add_ge_of_tvDist L₁ L₂
      (hmeas₁.comp measurable_snd).aemeasurable
      (hmeas₂.comp measurable_snd).aemeasurable
      (fun p => hsep p.2)
  have h2div : (2 : ℝ≥0∞) * (Δ / 2) = Δ := by
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]
  have h2 : 2 * ((Δ / 2) * (1 - OpenTheory.Probability.tvDist s₁.sampling s₂.sampling)) ≤ 2 * M := by
    calc 2 * ((Δ / 2) * (1 - OpenTheory.Probability.tvDist s₁.sampling s₂.sampling))
        = (2 * (Δ / 2)) * (1 - OpenTheory.Probability.tvDist s₁.sampling s₂.sampling) :=
          (mul_assoc _ _ _).symm
      _ = Δ * (1 - OpenTheory.Probability.tvDist s₁.sampling s₂.sampling) := by
          rw [h2div]
      _ ≤ Δ * (1 - OpenTheory.Probability.tvDist L₁ L₂) := by
          gcongr
      _ ≤ (∫⁻ p, ennExcessRisk s₁ p.2 ∂L₁) + (∫⁻ p, ennExcessRisk s₂ p.2 ∂L₂) := hsum
      _ ≤ M + M := add_le_add hE₁ hE₂
      _ = 2 * M := (two_mul M).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

/-- **Le Cam's two-point method (indistinguishable case, unified `Setup`):**
if two setups `s₁, s₂ ∈ R` share the exact same dataset law (`s₁.sampling = s₂.sampling`) and
their `ℝ≥0∞` excess risks satisfy `Δ ≤ ennExcessRisk s₁ θ + ennExcessRisk s₂ θ` at every `θ`,
then every algorithm class whose learning law is a probability measure has minimax expected
excess risk at least `Δ / 2`. -/
theorem minimaxExcess_ge_of_sampling_eq [MeasurableSpace O] [MeasurableSpace Θ]
    {R : Region X Y O Θ U T D} {𝒜 : Set (Algorithm T D U Θ)} (t : T)
    {s₁ s₂ : Setup X Y O Θ U T D} (h₁ : s₁ ∈ R) (h₂ : s₂ ∈ R)
    (hS : s₁.sampling = s₂.sampling) (hmeas₁ : Measurable (ennExcessRisk s₁))
    {Δ : ℝ≥0∞} (hsep : ∀ θ, Δ ≤ ennExcessRisk s₁ θ + ennExcessRisk s₂ θ)
    (hprob : ∀ A ∈ 𝒜, IsProbabilityMeasure (learningLaw (s₁.withAlgorithm A) t)) :
    MinimaxExcess R 𝒜 t (Δ / 2) := by
  unfold MinimaxExcess minimaxExcess
  refine le_iInf₂ fun A hA => ?_
  have := hprob A hA
  set L := learningLaw (s₁.withAlgorithm A) t with hLdef
  set M := ⨆ s ∈ R, expectedExcess (s.withAlgorithm A) t
  have hE₁ : ∫⁻ p, ennExcessRisk s₁ p.2 ∂L ≤ M := by
    dsimp only [M]
    exact le_iSup₂ (f := fun s (_ : s ∈ R) => expectedExcess (s.withAlgorithm A) t) s₁ h₁
  have hE₂ : ∫⁻ p, ennExcessRisk s₂ p.2 ∂L ≤ M := by
    rw [hLdef, learningLaw_withAlgorithm_eq hS]
    dsimp only [M]
    exact le_iSup₂ (f := fun s (_ : s ∈ R) => expectedExcess (s.withAlgorithm A) t) s₂ h₂
  have h2div : (2 : ℝ≥0∞) * (Δ / 2) = Δ := by
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]
  have h2 : 2 * (Δ / 2) ≤ 2 * M := by
    calc 2 * (Δ / 2)
        = Δ := h2div
      _ = ∫⁻ _, Δ ∂L := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ p, (ennExcessRisk s₁ p.2 + ennExcessRisk s₂ p.2) ∂L :=
          lintegral_mono fun p => hsep p.2
      _ = (∫⁻ p, ennExcessRisk s₁ p.2 ∂L) + (∫⁻ p, ennExcessRisk s₂ p.2 ∂L) :=
          lintegral_add_left' (hmeas₁.comp measurable_snd).aemeasurable _
      _ ≤ M + M := add_le_add hE₁ hE₂
      _ = 2 * M := (two_mul M).symm
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

/-! ## No Learner Extrapolates Beyond the Training Support -/

/-- Under `Objective.ZeroOne`, `pointLossENN` agrees with the `{0, 1}` indicator in `ℝ≥0∞`. -/
theorem pointLossENN_eq_ite_of_zeroOne [DecidableEq Y]
    {s : Setup X Y Y Θ U T D} (hl : Objective.ZeroOne s.loss) (θ : Θ) (z : X × Y) :
    pointLossENN s θ z = if s.model θ z.1 = z.2 then (0 : ℝ≥0∞) else 1 := by
  unfold pointLossENN pointLoss
  rw [hl]
  by_cases h : s.model θ z.1 = z.2
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top (1 : ℝ)), EReal.toReal_coe, ENNReal.ofReal_one]

/-- On a noiseless `0-1` setup, `ennRisk s θ = taskDist s.world.population (s.model θ) f`
and `ennBayesRisk s = 0`, so `ennExcessRisk s θ = taskDist s.world.population (s.model θ) f`. -/
theorem ennExcessRisk_eq_taskDist_of_zeroOne [DecidableEq Y]
    {s : Setup X Y Y Θ U T D} [SFinite s.world.population]
    {f : X → Y} (hf : Task.Deterministic s.world.task f)
    (hl : Objective.ZeroOne s.loss) (θ : Θ)
    (hmeas : Measurable (pointLossENN s θ)) :
    ennExcessRisk s θ = taskDist s.world.population (s.model θ) f := by
  have hpt : (fun z : X × Y => pointLossENN s θ z) =
      fun z : X × Y => if s.model θ z.1 = z.2 then (0 : ℝ≥0∞) else 1 :=
    funext (pointLossENN_eq_ite_of_zeroOne hl θ)
  have hrisk : ennRisk s θ = taskDist s.world.population (s.model θ) f := by
    unfold ennRisk dataLaw
    rw [hpt]
    exact hf.zeroOne_ennRisk_eq_taskDist s.world (hpt ▸ hmeas)
  have hbayes : ennBayesRisk s = 0 := by
    unfold ennBayesRisk dataLaw
    have hfun : ∀ g : {g : X → Y // Measurable g},
        (fun z : X × Y => (s.loss (g.val z.1) z.2).toENNReal) =
          fun z : X × Y => if g.val z.1 = z.2 then (0 : ℝ≥0∞) else 1 := by
      intro g; funext z; rw [hl]
      by_cases h : g.val z.1 = z.2
      · simp [h]
      · simp only [h, ↓reduceIte]
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top (1 : ℝ)), EReal.toReal_coe, ENNReal.ofReal_one]
    simp_rw [hfun]
    exact hf.zeroOne_bayesEnnRisk_eq_zero s.world
  rw [ennExcessRisk, hrisk, hbayes, tsub_zero]

/-- **No learner extrapolates beyond the training support:**
training inputs are drawn from `Q` (`Sampling.Shifted`), labels come from noiseless tasks
`f₁, f₂` agreeing `Q`-almost everywhere, and loss is `0-1`. Then every algorithm class whose
learning law is a probability measure has minimax expected excess risk at least
`taskDist s₁.world.population f₁ f₂ / 2`. -/
theorem minimaxExcess_ge_extrapolation [DecidableEq Y] [MeasurableSpace Θ] {n : ℕ}
    {R : BatchRegion X Y Y Θ U n} {𝒜 : Set (Algorithm ℕ (Fin n → X × Y) U Θ)} (t : ℕ)
    {s₁ s₂ : BatchSetup X Y Y Θ U n} (h₁ : s₁ ∈ R) (h₂ : s₂ ∈ R)
    {Q : Measure X} [IsProbabilityMeasure Q]
    (hS₁ : Sampling.Shifted (Q ⊗ₘ s₁.world.task) s₁.sampling)
    (hS₂ : Sampling.Shifted (Q ⊗ₘ s₂.world.task) s₂.sampling)
    {f₁ f₂ : X → Y} (hf₁ : Task.Deterministic s₁.world.task f₁)
    (hf₂ : Task.Deterministic s₂.world.task f₂)
    (hagree : f₁ =ᵐ[Q] f₂) [IsProbabilityMeasure s₁.world.population]
    (hP : s₂.world.population = s₁.world.population) (hm : s₂.model = s₁.model)
    (hl₁ : Objective.ZeroOne s₁.loss) (hl₂ : Objective.ZeroOne s₂.loss)
    (hℓ : ∀ θ, Measurable (pointLossENN s₁ θ)) (hmeas₁ : Measurable (ennExcessRisk s₁))
    (hprob : ∀ A ∈ 𝒜, IsProbabilityMeasure (learningLaw (s₁.withAlgorithm A) t)) :
    MinimaxExcess R 𝒜 t (taskDist s₁.world.population f₁ f₂ / 2) := by
  have := hf₁.isMarkovKernel
  have := hf₂.isMarkovKernel
  have : IsProbabilityMeasure s₂.world.population := hP ▸ inferInstance
  have hS : s₁.sampling = s₂.sampling := by
    unfold Sampling.Shifted Sampling.IID at hS₁ hS₂
    have hκ : s₁.world.task =ᵐ[Q] s₂.world.task := by
      filter_upwards [hagree] with x hx
      rw [hf₁ x, hf₂ x, hx]
    rw [hS₁, hS₂, Measure.compProd_congr hκ]
  have hloss : s₂.loss = s₁.loss := by
    unfold Objective.ZeroOne at hl₁ hl₂
    rw [hl₁, hl₂]
  have hpl : ∀ θ, pointLossENN s₂ θ = pointLossENN s₁ θ := fun θ => by
    funext z
    simp only [pointLossENN, pointLoss, hm, hloss]
  refine minimaxExcess_ge_of_sampling_eq t h₁ h₂ hS hmeas₁ (fun θ => ?_) hprob
  rw [ennExcessRisk_eq_taskDist_of_zeroOne hf₁ hl₁ θ (hℓ θ),
    ennExcessRisk_eq_taskDist_of_zeroOne hf₂ hl₂ θ (hpl θ ▸ hℓ θ), hP, hm]
  calc taskDist s₁.world.population f₁ f₂
      ≤ taskDist s₁.world.population f₁ (s₁.model θ) +
          taskDist s₁.world.population (s₁.model θ) f₂ :=
        taskDist_triangle _ _ _ _
    _ = taskDist s₁.world.population (s₁.model θ) f₁ +
          taskDist s₁.world.population (s₁.model θ) f₂ := by
        rw [taskDist_comm _ f₁]

/-! ## `TheoremFamily` Exports & Kernel-Checked Dominance Edge (`TV Le Cam ⪰ Indistinguishable`) -/

/-- Canonical guarantee signature for minimax excess-risk lower bounds. -/
def minimaxLowerSignature : GuaranteeSignature where
  observable := .populationRisk
  operator := .valueBound
  quantifier := .minimax
  modality := .lower

/-- Bundled problem instance for two-point minimax lower bounds over region `R` and algorithm
class `𝒜` at horizon `t`. -/
structure TwoPointMinimaxInstance (X Y O Θ U T D : Type*) [Zero T]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D] where
  region : Region X Y O Θ U T D
  algClass : Set (Algorithm T D U Θ)
  horizon : T
  s₁ : Setup X Y O Θ U T D
  s₂ : Setup X Y O Θ U T D
  sep : ℝ≥0∞

/-- `TheoremFamily`: Quantitative TV Le Cam two-point minimax lower bound. -/
def minimax_tv_family [MeasurableSpace O] [MeasurableSpace Θ] :
    TheoremFamily (TwoPointMinimaxInstance X Y O Θ U T D) where
  region := {I | I.s₁ ∈ I.region ∧ I.s₂ ∈ I.region ∧
    IsProbabilityMeasure I.s₁.sampling ∧ IsProbabilityMeasure I.s₂.sampling ∧
    Measurable (ennExcessRisk I.s₁) ∧ Measurable (ennExcessRisk I.s₂) ∧
    (∀ θ, I.sep ≤ ennExcessRisk I.s₁ θ + ennExcessRisk I.s₂ θ) ∧
    (∀ A ∈ I.algClass, Measurable (fun d : D => A.paramLaw d I.horizon) ∧
      ∀ d : D, IsProbabilityMeasure (A.paramLaw d I.horizon))}
  conclusion := fun I =>
    MinimaxExcess I.region I.algClass I.horizon
      ((I.sep / 2) * (1 - OpenTheory.Probability.tvDist I.s₁.sampling I.s₂.sampling))
  family := .limits
  signature := minimaxLowerSignature
  proved := by
    rintro I ⟨h₁, h₂, hP₁, hP₂, hm₁, hm₂, hsep, halg⟩
    exact minimaxExcess_ge_of_tvDist I.horizon h₁ h₂ hm₁ hm₂ hsep halg

/-- `TheoremFamily`: Indistinguishable (`s₁.sampling = s₂.sampling`) two-point minimax lower
bound on Markov-algorithm classes. -/
def minimax_indist_family [MeasurableSpace O] [MeasurableSpace Θ] :
    TheoremFamily (TwoPointMinimaxInstance X Y O Θ U T D) where
  region := {I | I.s₁ ∈ I.region ∧ I.s₂ ∈ I.region ∧
    I.s₁.sampling = I.s₂.sampling ∧
    IsProbabilityMeasure I.s₁.sampling ∧
    Measurable (ennExcessRisk I.s₁) ∧ Measurable (ennExcessRisk I.s₂) ∧
    (∀ θ, I.sep ≤ ennExcessRisk I.s₁ θ + ennExcessRisk I.s₂ θ) ∧
    (∀ A ∈ I.algClass, Measurable (fun d : D => A.paramLaw d I.horizon) ∧
      ∀ d : D, IsProbabilityMeasure (A.paramLaw d I.horizon))}
  conclusion := fun I => MinimaxExcess I.region I.algClass I.horizon (I.sep / 2)
  family := .limits
  signature := minimaxLowerSignature
  proved := by
    rintro I ⟨h₁, h₂, hS, hP₁, hm₁, hm₂, hsep, halg⟩
    have : IsProbabilityMeasure I.s₂.sampling := hS ▸ hP₁
    have h := minimaxExcess_ge_of_tvDist I.horizon h₁ h₂ hm₁ hm₂ hsep halg
    simpa [hS] using h

/-- **Kernel-checked dominance edge:** the quantitative TV Le Cam two-point lower bound strictly
generalizes and dominates the indistinguishable two-point lower bound (`TV Le Cam ⪰ Indist`). -/
theorem minimax_tv_dominates_indist [MeasurableSpace O] [MeasurableSpace Θ] :
    Dominates
      (minimax_tv_family (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (T := T) (D := D)).toClaimSpec
      (minimax_indist_family (X := X) (Y := Y) (O := O) (Θ := Θ) (U := U) (T := T) (D := D)).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨h₁, h₂, hS, hP₁, hm₁, hm₂, hsep, halg⟩
    exact ⟨h₁, h₂, hP₁, hS ▸ hP₁, hm₁, hm₂, hsep, halg⟩
  · rintro I ⟨_, _, hS, _, _, _, _, _⟩ htv
    dsimp only [minimax_tv_family, minimax_indist_family] at htv ⊢
    simpa [hS] using htv

end OpenTheory.Theorems.Limits.Minimax
