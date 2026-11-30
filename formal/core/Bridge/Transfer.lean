import Assumptions.Near
import Theory.Regions.ZeroOne
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Transfer of guarantees to a neighbourhood of a region

The bridge (`Bridge.Tester.locate`) places a real task in a neighbourhood `Near ε T` of a task
region, never in `T` itself. This file says what survives the move, **setting by setting**: if
the retaskings of a setting `s` to the targets of `T` (same population, model and loss,
`retask`) give `θ` risk at most `b`, and the target of `s` is `ε`-close to `T`, then `s` gives `θ`
risk at most `b + B ε` for a loss in `[0, B]` (`risk_le_of_near`; region form `Holds.near`,
with the premise as the region `RetaskBound`); comparisons between two parameters cost `2 B ε`
(`risk_le_compare_of_near`, `Holds.near_compare`). `exampleSetting_mem` shows the premises are
satisfiable by a setting outside the exact region.

The premise is per setting on purpose: a bound assumed on *all* of `TaskIn T`, where population,
model and loss are free, could not hold for any finite `b` in general. The price is paid in the same task distance
(`Assumptions.taskDist`) that the testers measure.

Ingredients:
* `risk_eq_integral`: for a noiseless task with target `f`, `s.risk θ` is the integral of the
  loss of `θ` against `f x` under the population (Mathlib `Measure.compProd_deterministic`);
* `abs_risk_sub_le`: two settings that differ only in their (noiseless) task have risks within
  `B · taskDist P f g`.

The guarantees transferred here concern the population risk of fixed parameters, which depends
on the task only through the law of one example. Guarantees about trained parameters also depend
on the sampling axis, whose law changes with the task; they are not covered. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Bridge

open Assumptions

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- The risk of a setting with noiseless task `f` is the loss of `θ` against `f x`, averaged
over the population (`Setting.risk_eq_integral`, in `Theory.Regions.ZeroOne`). -/
theorem risk_eq_integral (s : Setting X Y O Θ U n) [SFinite s.population] {f : X → Y}
    (hκ : Task.Deterministic s.task f) {θ : Θ} (hℓ : Measurable (s.pointLoss θ)) :
    s.risk θ = ∫ x, s.loss (s.model θ x) (f x) ∂s.population :=
  s.risk_eq_integral hκ hℓ

/-- **Risk transfer.** Two settings with the same population, model and loss, whose noiseless
tasks `f` and `g` disagree on a set of mass `taskDist P f g`, have population risks within
`B · taskDist P f g` when the loss takes values in `[0, B]`. -/
theorem abs_risk_sub_le (s s' : Setting X Y O Θ U n) (hP : s'.population = s.population)
    (hm : s'.model = s.model) (hl : s'.loss = s.loss) [IsFiniteMeasure s.population]
    {f g : X → Y} (hκ : Task.Deterministic s.task f) (hκ' : Task.Deterministic s'.task g)
    {B : ℝ} (hB : ∀ o y, 0 ≤ s.loss o y ∧ s.loss o y ≤ B) {θ : Θ}
    (hℓ : Measurable (s.pointLoss θ)) :
    |s.risk θ - s'.risk θ| ≤ B * (taskDist s.population f g).toReal := by
  have hf := hκ.measurable
  have hg := hκ'.measurable
  have hℓ' : Measurable (s'.pointLoss θ) := by
    have : s'.pointLoss θ = s.pointLoss θ := by
      funext z
      simp only [Setting.pointLoss, hm, hl]
    rwa [this]
  have : IsFiniteMeasure s'.population := hP ▸ inferInstance
  rw [risk_eq_integral s hκ hℓ, risk_eq_integral s' hκ' hℓ', hP, hm, hl]
  set P := s.population
  set a : X → ℝ := fun x => s.loss (s.model θ x) (f x)
  set b : X → ℝ := fun x => s.loss (s.model θ x) (g x)
  set D : Set X := {x | f x ≠ g x}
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
  have hpoint : ∀ x, ENNReal.ofReal |a x - b x| ≤ D.indicator (fun _ => ENNReal.ofReal B) x := by
    intro x
    by_cases hx : f x = g x
    · have : x ∉ D := by simp [D, hx]
      simp [a, b, hx, this]
    · have : x ∈ D := hx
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
    _ ≤ (ENNReal.ofReal B * P D).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ((lintegral_mono hpoint).trans (lintegral_indicator_const_le D _))
    _ = B * (taskDist P f g).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0]
        rfl

/-! ## Guarantees on a neighbourhood -/

/-- Regularity that the transfer needs on a setting: a finite population, a loss with values in
`[0, B]`, and a measurable loss of the parameters `θ`. -/
def RiskRegular (B : ℝ) (θ : Θ) : Region X Y O Θ U n :=
  {s | IsFiniteMeasure s.population ∧ (∀ o y, 0 ≤ s.loss o y ∧ s.loss o y ≤ B) ∧
    Measurable (s.pointLoss θ)}

/-- The same setting with the noiseless task of target `g`. -/
def retask (s : Setting X Y O Θ U n) {g : X → Y} (hg : Measurable g) : Setting X Y O Θ U n :=
  { s with task := Kernel.deterministic g hg }

/-- From a setting near `T`, a setting of `TaskIn T` with the same population, model and loss
whose risk is within `B ε'` of the original one, for any finite `ε' > ε`. -/
theorem exists_retask_near {T : Set (X → Y)} (hT : ∀ g ∈ T, Measurable g) {ε ε' : ℝ≥0∞}
    (hεε' : ε < ε') (hε' : ε' ≠ ⊤) {B : ℝ} (hB0 : 0 ≤ B) {θ : Θ} {s : Setting X Y O Θ U n}
    (hs : s ∈ Near ε T) (hreg : s ∈ RiskRegular B θ) :
    ∃ s' ∈ (TaskIn T : Region X Y O Θ U n), s'.population = s.population ∧
      s'.model = s.model ∧ s'.loss = s.loss ∧ |s.risk θ - s'.risk θ| ≤ B * ε'.toReal := by
  obtain ⟨f, hκ, hd⟩ := hs
  obtain ⟨hfin, hB, hℓ⟩ := hreg
  obtain ⟨g, hgT, hfg⟩ := exists_taskDist_lt_of_distToSet_lt (hd.trans_lt hεε')
  refine ⟨retask s (hT g hgT), ⟨g, hgT, fun x => Kernel.deterministic_apply (hT g hgT) x⟩, rfl, rfl, rfl,
    ?_⟩
  calc |s.risk θ - (retask s (hT g hgT)).risk θ|
      ≤ B * (taskDist s.population f g).toReal :=
        abs_risk_sub_le s (retask s (hT g hgT)) rfl rfl rfl hκ (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ
    _ ≤ B * ε'.toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hε' hfg.le) hB0

/-- The retaskings of `s` to every (measurable) target of `T` give `θ` risk at most `b`. Only
the population, model and loss of `s` matter: this is the exact-region guarantee, read at the
setting's own population, model and loss. -/
def RetaskBound (T : Set (X → Y)) (θ : Θ) (b : ℝ) : Region X Y O Θ U n :=
  {s | ∀ g ∈ T, ∀ hg : Measurable g, (retask s hg).risk θ ≤ b}

/-- The retaskings of `s` to every (measurable) target of `T` make `θ` beat `θ'` by `b`. -/
def RetaskCompare (T : Set (X → Y)) (θ θ' : Θ) (b : ℝ) : Region X Y O Θ U n :=
  {s | ∀ g ∈ T, ∀ hg : Measurable g, (retask s hg).risk θ ≤ (retask s hg).risk θ' + b}

@[simp] theorem retask_population (s : Setting X Y O Θ U n) {g : X → Y} (hg : Measurable g) :
    (retask s hg).population = s.population := rfl

@[simp] theorem retask_pointLoss (s : Setting X Y O Θ U n) {g : X → Y} (hg : Measurable g) :
    (retask s hg).pointLoss = s.pointLoss := rfl

/-- A retasking to a target of `T` lies in the exact region `TaskIn T`. -/
theorem retask_mem_taskIn {T : Set (X → Y)} (s : Setting X Y O Θ U n) {g : X → Y}
    (hgT : g ∈ T) (hg : Measurable g) : retask s hg ∈ (TaskIn T : Region X Y O Θ U n) :=
  ⟨g, hgT, fun x => Kernel.deterministic_apply hg x⟩

/-- A guarantee proved on any region `R` that contains the retaskings of `s` to `T` gives the
premise `RetaskBound` of the transfer theorems. -/
theorem mem_retaskBound_of_holds {T : Set (X → Y)} {θ : Θ} {b : ℝ}
    {R : Region X Y O Θ U n} (h : Holds R fun s => s.risk θ ≤ b) {s : Setting X Y O Θ U n}
    (hR : ∀ g ∈ T, ∀ hg : Measurable g, retask s hg ∈ R) : s ∈ RetaskBound T θ b :=
  fun g hgT hg => h _ (hR g hgT hg)

/-- **Transfer of a risk bound to a neighbourhood, for one setting.** If every retasking of `s`
to a target of `T` gives `θ` risk at most `b`, and the target of `s` is `ε`-close to `T` (finite
`ε`), then `s` gives `θ` risk at most `b + B ε`, for a loss with values in `[0, B]`. -/
theorem risk_le_of_near {T : Set (X → Y)} (hT : ∀ g ∈ T, Measurable g) {θ : Θ} {b B : ℝ}
    (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setting X Y O Θ U n} (hs : s ∈ Near ε T)
    (hreg : s ∈ RiskRegular B θ) (h : s ∈ RetaskBound T θ b) :
    s.risk θ ≤ b + B * ε.toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (B + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hεε' : ε < ε + ENNReal.ofReal δ := ENNReal.lt_add_right hε (by simpa using hδ)
  have hε' : ε + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
  obtain ⟨f, hκ, hd⟩ := hs
  obtain ⟨hfin, hB, hℓ⟩ := hreg
  obtain ⟨g, hgT, hfg⟩ := exists_taskDist_lt_of_distToSet_lt (hd.trans_lt hεε')
  have hclose := abs_risk_sub_le s (retask s (hT g hgT)) rfl rfl rfl hκ
    (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ
  have hdist : (taskDist s.population f g).toReal ≤ ε.toReal + δ := by
    rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hε ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono hε' hfg.le
  have hb := h g hgT (hT g hgT)
  have hBδ : B * δ ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e1 := (abs_le.mp hclose).2
  have m1 := mul_le_mul_of_nonneg_left hdist hB0
  nlinarith

/-- **Transfer of a comparison, for one setting.** If every retasking of `s` to a target of `T`
makes `θ` beat `θ'` by `b`, and the target of `s` is `ε`-close to `T`, then on `s` itself `θ`
beats `θ'` by `b + 2 B ε`. -/
theorem risk_le_compare_of_near {T : Set (X → Y)} (hT : ∀ g ∈ T, Measurable g) {θ θ' : Θ}
    {b B : ℝ} (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setting X Y O Θ U n}
    (hs : s ∈ Near ε T) (hreg : s ∈ RiskRegular B θ) (hreg' : s ∈ RiskRegular B θ')
    (h : s ∈ RetaskCompare T θ θ' b) :
    s.risk θ ≤ s.risk θ' + b + 2 * B * ε.toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ : ℝ := η / (2 * B + 1)
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hεε' : ε < ε + ENNReal.ofReal δ := ENNReal.lt_add_right hε (by simpa using hδ)
  have hε' : ε + ENNReal.ofReal δ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hε, ENNReal.ofReal_ne_top⟩
  -- one nearby exact setting serves both parameters
  obtain ⟨f, hκ, hd⟩ := hs
  obtain ⟨hfin, hB, hℓ⟩ := hreg
  obtain ⟨-, -, hℓ'⟩ := hreg'
  obtain ⟨g, hgT, hfg⟩ := exists_taskDist_lt_of_distToSet_lt (hd.trans_lt hεε')
  set s' := retask s (hT g hgT)
  have hdist : (taskDist s.population f g).toReal ≤ ε.toReal + δ := by
    rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hε ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono hε' hfg.le
  have h1 := abs_risk_sub_le s s' rfl rfl rfl hκ
    (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ
  have h2 := abs_risk_sub_le s s' rfl rfl rfl hκ
    (fun x => Kernel.deterministic_apply (hT g hgT) x) hB hℓ'
  have hb := h g hgT (hT g hgT)
  have hBδ : 2 * B * δ ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2).1
  have m1 := mul_le_mul_of_nonneg_left hdist hB0
  nlinarith

/-- **Region form of the risk transfer.** On the settings `ε`-close to `T` whose retaskings to
`T` satisfy the risk bound `b`, the bound holds up to `B ε`. -/
theorem Holds.near {T : Set (X → Y)} (hT : ∀ g ∈ T, Measurable g) {θ : Θ} {b B : ℝ}
    (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (Near ε T ∩ RiskRegular B θ ∩ RetaskBound T θ b : Region X Y O Θ U n)
      fun s => s.risk θ ≤ b + B * ε.toReal :=
  fun _ ⟨⟨hs, hreg⟩, h⟩ => risk_le_of_near hT hB0 hε hs hreg h

/-- **Region form of the comparison transfer**, with price `2 B ε`. -/
theorem Holds.near_compare {T : Set (X → Y)} (hT : ∀ g ∈ T, Measurable g) {θ θ' : Θ} {b B : ℝ}
    (hB0 : 0 ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) :
    Holds (Near ε T ∩ RiskRegular B θ ∩ RiskRegular B θ' ∩ RetaskCompare T θ θ' b :
        Region X Y O Θ U n)
      fun s => s.risk θ ≤ s.risk θ' + b + 2 * B * ε.toReal :=
  fun _ ⟨⟨⟨hs, hreg⟩, hreg'⟩, h⟩ => risk_le_compare_of_near hT hB0 hε hs hreg hreg' h

/-! ## Non-vacuity -/

/-- The `0`–`1` loss on bits. -/
def exampleLoss (o y : Bool) : ℝ := if o = y then 0 else 1

theorem exampleLoss_mem (o y : Bool) : 0 ≤ exampleLoss o y ∧ exampleLoss o y ≤ 1 := by
  unfold exampleLoss
  split_ifs <;> norm_num

@[simp] theorem exampleLoss_self (o : Bool) : exampleLoss o o = 0 := by simp [exampleLoss]

/-- A concrete setting for the transfer theorems: one input bit drawn as `true`, the constant
target `true`, the identity model and the `0`–`1` loss. Its target is not the identity, but agrees
with it on the population. -/
def exampleSetting : Setting Bool Bool Bool Unit Unit 0 where
  population := Measure.dirac true
  task := Kernel.deterministic (fun _ => true) measurable_const
  sampling := 0
  model := fun _ x => x
  algorithm := { init := 0, step := fun _ _ _ => 0, params := fun _ => () }
  loss := exampleLoss

theorem exampleSetting_pointLoss_measurable : Measurable (exampleSetting.pointLoss ()) :=
  measurable_of_countable _

theorem exampleSetting_near :
    exampleSetting ∈ (Near 0 {id} : Region Bool Bool Bool Unit Unit 0) := by
  refine ⟨fun _ => true, fun x => Kernel.deterministic_apply measurable_const x, ?_⟩
  refine (distToSet_le (Set.mem_singleton id)).trans (le_of_eq ?_)
  show (Measure.dirac true) {x : Bool | true ≠ id x} = 0
  rw [Measure.dirac_apply]
  simp

theorem exampleSetting_regular :
    exampleSetting ∈ (RiskRegular 1 () : Region Bool Bool Bool Unit Unit 0) := by
  exact ⟨inferInstanceAs (IsFiniteMeasure (Measure.dirac true)), exampleLoss_mem,
    exampleSetting_pointLoss_measurable⟩

theorem exampleSetting_retaskBound :
    exampleSetting ∈ (RetaskBound {id} () 0 : Region Bool Bool Bool Unit Unit 0) := by
  rintro _ rfl hg
  have hpop : (retask exampleSetting hg).population = Measure.dirac true := rfl
  have : IsFiniteMeasure (retask exampleSetting hg).population := by
    rw [hpop]; infer_instance
  have hℓ : Measurable ((retask exampleSetting hg).pointLoss ()) := by
    rw [retask_pointLoss]; exact exampleSetting_pointLoss_measurable
  rw [risk_eq_integral (retask exampleSetting hg) (f := id)
    (fun x => Kernel.deterministic_apply hg x) hℓ, hpop, integral_dirac]
  have hl : (retask exampleSetting hg).loss = exampleLoss := rfl
  have hm : (retask exampleSetting hg).model () = id := rfl
  rw [hl, hm]
  simp

theorem exampleSetting_not_taskIn :
    exampleSetting ∉ (TaskIn {id} : Region Bool Bool Bool Unit Unit 0) := by
  rintro ⟨_, rfl, hg⟩
  have h1 : Measure.dirac true = Measure.dirac false := hg false
  have := congrArg (fun μ : Measure Bool => μ {false}) h1
  simp at this

/-- The premises of `Holds.near` are satisfiable by a setting outside the exact region: the
example lies in `Near 0 {id}`, is regular, satisfies the retasking bound `0`, and is not in
`TaskIn {id}`. -/
theorem exampleSetting_mem :
    exampleSetting ∈ (Near 0 {id} ∩ RiskRegular 1 () ∩ RetaskBound {id} () 0 :
      Region Bool Bool Bool Unit Unit 0) ∧
    exampleSetting ∉ (TaskIn {id} : Region Bool Bool Bool Unit Unit 0) :=
  ⟨⟨⟨exampleSetting_near, exampleSetting_regular⟩, exampleSetting_retaskBound⟩,
    exampleSetting_not_taskIn⟩

/-- The transfer theorem applied to the example: its risk is at most `0 + 1 · 0`. -/
example : exampleSetting.risk () ≤ 0 + 1 * (0 : ℝ≥0∞).toReal :=
  Holds.near (T := {id}) (fun _ hg => hg ▸ measurable_id) zero_le_one ENNReal.zero_ne_top
    _ exampleSetting_mem.1

end OpenTheory.Bridge
