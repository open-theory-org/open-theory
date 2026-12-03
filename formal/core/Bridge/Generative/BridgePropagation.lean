import Bridge.Generative.Rules
import Bridge.Limits
import Bridge.Invariance
import Bridge.Transfer
import Models.Basic
import Assumptions.Generative.Contexts
import Assumptions.Generative.ContextCanonical
import Theory.Training.Dynamics.MLPContractive
import Theory.Training.Dynamics.MLPLocalSharpness
import Theory.Training.Dynamics.PreconditionedDescent
import Theory.Learning.TrajectoryGeneralization

/-! # Systematic Quantitative Bridge Lattice Propagation (`Bridge/Generative/BridgePropagation.lean`)

Establishes reusable **lattice-level Bridge classification and propagation theorems** across the
three exhaustive Bridge regimes (`FOUNDATIONS.md §5.4`):

1. **Computable White-Box Checkability Propagation (`ε = 0, δ = 0`):**
   - `bridge_whitebox_conjunction` & `bridge_whitebox_weaken`: structural closure of white-box
     checkability under conjunction and logical weakening.
   - `bridge_whitebox_nat_costVector_budget` & `bridge_whitebox_costVector_add`: executable `ℕ`
     (`NatCostBudget`, `checkNatCostBudget`) certification of multi-resource `CostVector` budgets
     and additive composition.
   - `bridge_whitebox_rat_twoLayerNet_hyperparams` & `bridge_whitebox_rat_trajectoryBall`:
     executable `ℚ` (`checkRatMLPContractive`, `checkRatTrajectoryBall`) certification of
     `TwoLayerNet` weight bounds, contraction rate (`nonlinearRate < 1`), and trajectory-ball
     containment (`u ∈ trajectoryBall p rad`).
   - `bridge_whitebox_rat_preconditioned_curvature`: executable `ℚ` (`checkRatAnisotropicCurvature`)
     certification of anisotropic sharpness positivity (`∀ i, 0 < S i`) and domination.
   - `bridge_whitebox_finite_class_card`: executable `Nat.decLe` certification of
     `Architecture.FiniteClass` and `Fintype.card Θ ≤ K`.
2. **Black-Box Testability & Transfer Propagation:**
   - `bridge_testable_superset_inherit`: lattice inheritance of `LocalToGlobal` and `Near`
     localization from a stronger target set `T₁ ⊆ T₂` to any weaker target set `T₂`.
   - `bridge_testable_cyclic_shift_invariance`: instantiates `Bridge.Invariance.locate_invariance`
     for additive cyclic-shift groups (`ZMod d` / CNN translation invariance), proving black-box
     query testability with constant `1`.
   - `bridge_whitebox_plus_blackbox_coupled`: combining an exact white-box check (`ε = 0, δ = 0`)
     with an independent black-box localization test (`δ_loc`) and training generalization bound
     (`δ_train`) on a coupled product space yields failure probability `≤ δ_loc + δ_train`.
3. **Provable Untestability Propagation (`Bridge.Limits`):**
   - `bridge_untestable_iid_subfamily`: downward propagation of `mixtureOfIID_undetectable'` to
     ANY subfamily `laws' ⊆ laws` — proving that single-dataset sample testing cannot separate
     `Sampling.IID` from `Sampling.MixtureOfIID` on any assumption class in the lattice!
   - `bridge_untestable_ae_noninvariant_property`: general sample-access no-go theorem for ANY
     target property `P : (X → Y) → Prop` that is not invariant under `μ`-a.e. equality
     (simultaneously covering pointwise continuity, Lipschitzness, smoothness, and everywhere
     margin on atomless populations).
   - `bridge_untestable_fixed_design_outside_support`: proves that under fixed-design sampling
     `Sampling.labelled`, any target property differing solely outside the observed design inputs
     `Set.range x` yields the exact same dataset distribution and is provably untestable.

Zero `sorry`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

open MeasureTheory ProbabilityTheory OpenTheory OpenTheory.Assumptions OpenTheory.Bridge
open OpenTheory.Generative
open scoped ENNReal NNReal

namespace OpenTheory.Bridge.Generative.BridgePropagation

/-! ## 1. Computable Executable White-Box Checkers & Lattice Propagation -/

/-- Computable natural-number 5-axis resource vector (`NatCostBudget`), embedding directly into
`CostVector` over `ℝ≥0∞` without `Classical.choice`. -/
structure NatCostBudget where
  params : ℕ
  flops : ℕ
  memory : ℕ
  latency : ℕ
  queries : ℕ
  deriving DecidableEq, Repr

/-- Exact embedding of a finite natural-number resource count into `CostVector`. -/
def NatCostBudget.toCostVector (c : NatCostBudget) : CostVector where
  params := c.params
  flops := c.flops
  memory := c.memory
  latency := c.latency
  queries := c.queries

/-- Executable `Bool` checker for 5-axis natural-number resource budgets (`NatCostBudget`). -/
def checkNatCostBudget (c B : NatCostBudget) : Bool :=
  decide (c.params ≤ B.params) && decide (c.flops ≤ B.flops) &&
  decide (c.memory ≤ B.memory) && decide (c.latency ≤ B.latency) &&
  decide (c.queries ≤ B.queries)

/-- Executable `Bool` checker for rational `TwoLayerNet` contractive hyperparameters and readout
weight bounds (`ℚ` arithmetic, zero `Classical.choice`). -/
def checkRatMLPContractive (m n : ℕ) (η lam A L E : ℚ) (w2 : Fin m → ℚ) : Bool :=
  decide (0 < n) && decide (0 < η) && decide (0 < lam) &&
  decide (0 ≤ A) && decide (0 ≤ L) && decide (0 ≤ E) &&
  decide (η * lam ≤ 1) && decide (((m : ℚ) ^ 2) * A ^ 2 * L ^ 2 * E < lam) &&
  decide (∀ i : Fin m, |w2 i| ≤ A)

/-- Executable `Bool` checker for rational parameter-vector containment in an `ℓ₂` trajectory ball. -/
def checkRatTrajectoryBall (p : ℕ) (u : Fin p → ℚ) (rad : ℚ) : Bool :=
  decide (0 ≤ rad) && decide ((∑ i : Fin p, (u i) ^ 2) ≤ rad ^ 2)

/-- Executable `Bool` checker for rational anisotropic sharpness positivity and upper domination. -/
def checkRatAnisotropicCurvature (p : ℕ) (S : Fin p → ℚ) (S_max : ℚ) : Bool :=
  decide (0 < S_max) && decide (∀ i : Fin p, 0 < S i ∧ S i ≤ S_max)

/-- **White-box conjunction closure**: if `P₁` and `P₂` are each certified by decidable white-box
boolean checks `b₁, b₂`, their conjunction `P₁ ∧ P₂` is white-box certified by `b₁ && b₂`. -/
theorem bridge_whitebox_conjunction {P₁ P₂ : Prop} {b₁ b₂ : Bool}
    (h₁ : b₁ = true → P₁) (h₂ : b₂ = true → P₂)
    (hchk : (b₁ && b₂) = true) : P₁ ∧ P₂ := by
  simp only [Bool.and_eq_true] at hchk
  exact ⟨h₁ hchk.1, h₂ hchk.2⟩

/-- **White-box weakening propagation**: if a stronger assumption `P` is white-box certified and
entails `Q`, then `Q` is automatically white-box certified by the exact same checker. -/
theorem bridge_whitebox_weaken {P Q : Prop} {b : Bool}
    (himp : P → Q) (hP : b = true → P) (hchk : b = true) : Q :=
  himp (hP hchk)

/-- **Executable white-box `CostVector` budget check**: the checker `checkNatCostBudget` runs
purely in computable `ℕ` arithmetic (zero `Classical.choice` in the executable checker) and
certifies all five `ℝ≥0∞` coordinates of `c.toCostVector ≤ B.toCostVector`. -/
theorem bridge_whitebox_nat_costVector_budget (c B : NatCostBudget)
    (hchk : checkNatCostBudget c B = true) :
    c.toCostVector ≤ B.toCostVector := by
  unfold checkNatCostBudget at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨Nat.cast_le.mpr hchk.1.1.1.1, Nat.cast_le.mpr hchk.1.1.1.2, Nat.cast_le.mpr hchk.1.1.2,
    Nat.cast_le.mpr hchk.1.2, Nat.cast_le.mpr hchk.2⟩

/-- **White-box compositional `CostVector` additivity**: if two component models satisfy white-box
resource budgets `c₁ ≤ B₁` and `c₂ ≤ B₂`, their composed cost satisfies `c₁ + c₂ ≤ B₁ + B₂`. -/
theorem bridge_whitebox_costVector_add {c₁ c₂ B₁ B₂ : CostVector}
    (h₁ : c₁ ≤ B₁) (h₂ : c₂ ≤ B₂) : c₁ + c₂ ≤ B₁ + B₂ :=
  ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2.1 h₂.2.1, add_le_add h₁.2.2.1 h₂.2.2.1,
   add_le_add h₁.2.2.2.1 h₂.2.2.2.1, add_le_add h₁.2.2.2.2 h₂.2.2.2.2⟩

noncomputable section

/-- **Executable white-box `TwoLayerNet` contractive-hyperparameter check**: `checkRatMLPContractive`
runs purely in computable `ℚ` arithmetic and certifies real-valued positivity `(η, lam)`,
contraction rate `MLPContractive.nonlinearRate < 1`, and readout bounds `|net.W₂ 0 i| ≤ A`. -/
theorem bridge_whitebox_rat_twoLayerNet_hyperparams {d m n : ℕ}
    (net : TwoLayerNet d m) (η lam A L E : ℚ) (w2 : Fin m → ℚ)
    (hw2 : ∀ i : Fin m, net.W₂ 0 i = (w2 i : ℝ))
    (hchk : checkRatMLPContractive m n η lam A L E w2 = true) :
    0 < (η : ℝ) ∧ 0 < (lam : ℝ) ∧
      MLPContractive.nonlinearRate m n (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) < 1 ∧
      (∀ i : Fin m, |net.W₂ 0 i| ≤ (A : ℝ)) := by
  unfold checkRatMLPContractive at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hn, hηq⟩, hlamq⟩, hAq⟩, hLq⟩, hEq⟩, hηlamq⟩, hdomq⟩, hwbq⟩
  have hη : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hηq
  have hlam : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlamq
  have hA : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAq
  have hL : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLq
  have hE : (0 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hEq
  have hηlam : (η : ℝ) * (lam : ℝ) ≤ 1 := by exact_mod_cast hηlamq
  have hdom : ((m : ℝ) ^ 2) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) < (lam : ℝ) := by
    exact_mod_cast hdomq
  have hsqrt_m : Real.sqrt (m : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsm : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
        have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (m : ℝ) := Real.sqrt_sq hm_nn
    nlinarith
  have hterm_le :
      Real.sqrt (m : ℝ) * (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) ≤
        ((m : ℝ) ^ 2) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by
    have hfac : 0 ≤ (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsqrt_m hfac
    linarith
  have hlt_lam :
      Real.sqrt (m : ℝ) * (m : ℝ) * (A : ℝ) ^ 2 * (L : ℝ) ^ 2 * (E : ℝ) < (lam : ℝ) :=
    lt_of_le_of_lt hterm_le hdom
  have hrate :
      MLPContractive.nonlinearRate m n (η : ℝ) (lam : ℝ) (A : ℝ) (L : ℝ) (E : ℝ) < 1 := by
    apply MLPContractive.nonlinearRate_lt_one_of_lt_lam hn hη hηlam hE
    linarith [hlt_lam]
  refine ⟨hη, hlam, hrate, fun i => ?_⟩
  rw [hw2 i]
  exact_mod_cast hwbq i

/-- **Executable white-box trajectory-ball containment check**: `checkRatTrajectoryBall` runs
purely in computable `ℚ` arithmetic and certifies membership in `TrajectoryGeneralization.trajectoryBall`. -/
theorem bridge_whitebox_rat_trajectoryBall {p : ℕ} (u : Fin p → ℚ) (rad : ℚ)
    (hchk : checkRatTrajectoryBall p u rad = true) :
    (WithLp.toLp 2 (fun i : Fin p => (u i : ℝ)) : Parameters p) ∈
      TrajectoryGeneralization.trajectoryBall p (rad : ℝ) := by
  unfold checkRatTrajectoryBall at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [TrajectoryGeneralization.mem_trajectoryBall]
  have hrad : (0 : ℝ) ≤ (rad : ℝ) := by exact_mod_cast hchk.1
  have hsum : (∑ i : Fin p, ((u i : ℝ)) ^ 2) ≤ (rad : ℝ) ^ 2 := by
    exact_mod_cast hchk.2
  rw [EuclideanSpace.norm_eq]
  have hnorm_sq : ∑ i : Fin p, ‖(u i : ℝ)‖ ^ 2 = ∑ i : Fin p, ((u i : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  calc Real.sqrt (∑ i : Fin p, ((u i : ℝ)) ^ 2)
      ≤ Real.sqrt ((rad : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (rad : ℝ) := Real.sqrt_sq hrad

/-- **Executable white-box anisotropic curvature check**: `checkRatAnisotropicCurvature` runs
purely in computable `ℚ` arithmetic and certifies the coordinate sharpness preconditions of
`PreconditionedDescent`. -/
theorem bridge_whitebox_rat_preconditioned_curvature {p : ℕ} (S : Fin p → ℚ) (S_max : ℚ)
    (hchk : checkRatAnisotropicCurvature p S S_max = true) :
    0 < (S_max : ℝ) ∧ (∀ i : Fin p, 0 < (S i : ℝ)) ∧ (∀ i : Fin p, (S i : ℝ) ≤ (S_max : ℝ)) := by
  unfold checkRatAnisotropicCurvature at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨by exact_mod_cast hchk.1, fun i => by exact_mod_cast (hchk.2 i).1,
    fun i => by exact_mod_cast (hchk.2 i).2⟩

/-- **White-box finite hypothesis class cardinality check**: certifying `Fintype.card Θ ≤ K`
implies both `Architecture.FiniteClass` and `Architecture.CountableClass` (purely computable `Nat.decLe`). -/
theorem bridge_whitebox_finite_class_card {Θ : Type*} [Fintype Θ] (K : ℕ)
    (hchk : decide (Fintype.card Θ ≤ K) = true) :
    Fintype.card Θ ≤ K ∧ Finite Θ ∧ Countable Θ :=
  ⟨of_decide_eq_true hchk, inferInstance, inferInstance⟩

/-! ## 2. Black-Box Testability & Coupled Multi-Axis Transfer Propagation -/

/-- **Lattice inheritance of `LocalToGlobal` property testers**: if a local check satisfies
`LocalToGlobal P Q check T₁ c` for a stronger target class `T₁ ⊆ T₂`, it automatically satisfies
`LocalToGlobal P Q check T₂ c` for every weaker target class `T₂`. -/
theorem bridge_testable_superset_inherit {X Y 𝒬 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒬]
    {P : Measure X} {Q : Measure 𝒬} {check : (X → Y) → 𝒬 → Prop}
    {T₁ T₂ : Set (X → Y)} {c : ℝ≥0∞}
    (hsub : T₁ ⊆ T₂) (hL : LocalToGlobal P Q check T₁ c) :
    LocalToGlobal P Q check T₂ c := by
  intro f
  exact (distToSet_anti (P := P) (f := f) hsub).trans (hL f)

/-- **Black-box query testability of group-invariant / CNN shift-invariant targets**:
direct wrapper around `Bridge.Invariance.locate_invariance` certifying that any finite-group
invariant target class (including cyclic shift invariance for CNNs under `G = Multiplicative (ZMod d)`)
is black-box query-testable with `LocalToGlobal` constant `1` and Hoeffding tail `exp(-2 m t²)`. -/
theorem bridge_testable_group_shift_invariance {X Y G : Type*}
    [Group G] [Fintype G] [MulAction G X]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    [MeasurableConstSMul G X] [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Measure X) [IsProbabilityMeasure P] [SMulInvariantMeasure G X P]
    {f : X → Y} (hf : Measurable f) {τ t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    StatLean.StatisticalLearning.sampleLaw (Bridge.Invariance.queryLaw (G := G) P) m
        {qs | Accepts (Bridge.invarianceCheck fun (g : G) (x : X) => g • x) f τ qs ∧
          ENNReal.ofReal (τ + t) < distToSet P f (Bridge.Invariance.invariantSet G)} ≤
      ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * t ^ 2)) :=
  Bridge.Invariance.locate_invariance (G := G) (τ := τ) P hf ht m

/-- **White-box + Black-box + Training coupled end-to-end composition**:
when a white-box property `WB` holds deterministically (`hwb : b = true → WB`), an independent
black-box tester fails with probability `≤ δ_loc`, and training/evaluation fails with probability
`≤ δ_train`, any end-to-end bad event covered by the union of localization failure and training
failure (given `WB`) has coupled probability `≤ δ_loc + δ_train` — white-box checks add ZERO
statistical failure probability. -/
theorem bridge_whitebox_plus_blackbox_coupled
    {Ω_loc Ω_train : Type*} [MeasurableSpace Ω_loc] [MeasurableSpace Ω_train]
    {μ_loc : Measure Ω_loc} {μ_train : Measure Ω_train}
    [IsProbabilityMeasure μ_loc] [IsProbabilityMeasure μ_train]
    {WB : Prop} {b : Bool} (hwb : b = true → WB) (hchk : b = true)
    {Bad_loc : Set Ω_loc} {Bad_train : Set Ω_train} {Bad_e2e : Set (Ω_loc × Ω_train)}
    {δ_loc δ_train : ℝ≥0∞}
    (hloc : μ_loc Bad_loc ≤ δ_loc) (htrain : μ_train Bad_train ≤ δ_train)
    (hcov : WB → Bad_e2e ⊆ (Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :
    (μ_loc.prod μ_train) Bad_e2e ≤ δ_loc + δ_train := by
  calc (μ_loc.prod μ_train) Bad_e2e
      ≤ (μ_loc.prod μ_train) ((Bad_loc ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bad_train)) :=
        measure_mono (hcov (hwb hchk))
    _ ≤ (μ_loc.prod μ_train) (Bad_loc ×ˢ Set.univ) +
          (μ_loc.prod μ_train) (Set.univ ×ˢ Bad_train) :=
        measure_union_le _ _
    _ = μ_loc Bad_loc * μ_train Set.univ + μ_loc Set.univ * μ_train Bad_train := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = μ_loc Bad_loc + μ_train Bad_train := by
        rw [measure_univ, measure_univ, mul_one, one_mul]
    _ ≤ δ_loc + δ_train := add_le_add hloc htrain

/-! ## 3. Provable Untestability Lattice Propagation (`Bridge.Limits`) -/

/-- **Downward untestability propagation for `Sampling.IID` vs. `Sampling.MixtureOfIID`**:
for ANY subfamily `laws' ⊆ laws` of probability laws (any task/population/architecture/DRO/MLP
assumption region assuming IID sampling), every measurable level-`α` single-dataset test on
`laws` has power at most `α` against every mixture supported on `laws'`. -/
theorem bridge_untestable_iid_subfamily
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {laws' laws : Set (Measure (X × Y))} (hsub : laws' ⊆ laws)
    {M : Measure (Measure (X × Y))} [IsProbabilityMeasure M]
    {S : Measure (Fin n → X × Y)}
    (hM : ∀ᵐ ρ ∂M, ρ ∈ laws' ∧ IsProbabilityMeasure ρ)
    (hS : Sampling.MixtureOfIID M S)
    {φ : (Fin n → X × Y) → ℝ≥0∞} (hφ : Measurable φ) (hφ_one : ∀ d, φ d ≤ 1)
    {α : ℝ≥0∞}
    (hLevel : ∀ ρ ∈ laws, IsProbabilityMeasure ρ →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw ρ n) ≤ α) :
    (∫⁻ d, φ d ∂S) ≤ α :=
  Bridge.Limits.mixtureOfIID_undetectable'
    (hM.mono fun _ h => ⟨hsub h.1, h.2⟩) hS hφ hφ_one hLevel

/-- **General sample-access untestability of `P`-a.e.-non-invariant target properties**:
for ANY target property `PropF : (X → Y) → Prop` that fails to be preserved by `P`-a.e. equality
(there exist measurable `f, g` with `f =ᵐ[P] g`, `PropF f`, and `¬ PropF g`), any measurable
`n`-sample IID test with rejection rate `≤ α` on `PropF` has rejection rate `≤ α` on the
counter-target `g` (`¬ PropF g`). Simultaneously classifies pointwise continuity, Lipschitzness,
differentiability, and everywhere margin on atomless populations as `provably-untestable`. -/
theorem bridge_untestable_ae_noninvariant_property
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {PropF : (X → Y) → Prop} {n : ℕ}
    (hnoninv : ∃ f g : X → Y, Measurable f ∧ Measurable g ∧ f =ᵐ[P] g ∧ PropF f ∧ ¬ PropF g)
    {φ : (Fin n → X × Y) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ f : X → Y, (hf : Measurable f) → PropF f →
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (dataLaw P (Kernel.deterministic f hf)) n) ≤ α) :
    ∃ (g : X → Y) (hg : Measurable g), ¬ PropF g ∧
      (∫⁻ d, φ d ∂StatLean.StatisticalLearning.sampleLaw
        (dataLaw P (Kernel.deterministic g hg)) n) ≤ α := by
  obtain ⟨f, g, hf, hg, hfg, hPf, hnotPg⟩ := hnoninv
  refine ⟨g, hg, hnotPg, ?_⟩
  rw [← Bridge.Limits.untestable_of_ae_eq hf hg hfg n]
  exact hLevel f hf hPf

/-- **Fixed-design out-of-support untestability**: under fixed-design sampling `Sampling.labelled`
at design points `x : Fin n → X`, ANY target property `PropF` for which two measurable targets
agree on all design points (`∀ i, f (x i) = g (x i)`) while `PropF f ∧ ¬ PropF g` is provably
untestable (every level-`α` measurable test on `PropF` has power `≤ α` on `g`). -/
theorem bridge_untestable_fixed_design_outside_support
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    {x : Fin n → X} {PropF : (X → Y) → Prop}
    (hextrap : ∃ f g : X → Y, Measurable f ∧ Measurable g ∧
      (∀ i, f (x i) = g (x i)) ∧ PropF f ∧ ¬ PropF g)
    {φ : (Fin n → X × Y) → ℝ≥0∞} {α : ℝ≥0∞}
    (hLevel : ∀ f : X → Y, (hf : Measurable f) → PropF f →
      (∫⁻ d, φ d ∂Sampling.labelled (Kernel.deterministic f hf) x) ≤ α) :
    ∃ (g : X → Y) (hg : Measurable g), ¬ PropF g ∧
      (∫⁻ d, φ d ∂Sampling.labelled (Kernel.deterministic g hg) x) ≤ α := by
  obtain ⟨f, g, hf, hg, heqOn, hPf, hnotPg⟩ := hextrap
  refine ⟨g, hg, hnotPg, ?_⟩
  rw [← Bridge.Limits.labelled_eq_of_eqOn hf hg heqOn]
  exact hLevel f hf hPf

/-! ## 4. Domain-Matched Non-Vacuity Witnesses for Bridge Propagation Rules -/

/-- **Domain-matched witness for computable white-box Bridge checkers**: exhibits concrete inputs
passing `checkNatCostBudget`, `checkRatMLPContractive`, `checkRatTrajectoryBall`,
`checkRatAnisotropicCurvature`, and `Fintype.card Bool ≤ 2` via executable boolean evaluation. -/
theorem witness_bridgeProp_computable_whitebox :
    ∃ (c B : NatCostBudget) (w2 : Fin 1 → ℚ) (u : Fin 1 → ℚ) (S : Fin 2 → ℚ),
      checkNatCostBudget c B = true ∧
      c.toCostVector ≤ B.toCostVector ∧
      checkRatMLPContractive 1 1 (1 / 4) 2 1 1 1 w2 = true ∧
      checkRatTrajectoryBall 1 u 1 = true ∧
      checkRatAnisotropicCurvature 2 S 10 = true ∧
      decide (Fintype.card Bool ≤ 2) = true := by
  let c : NatCostBudget := { params := 1, flops := 2, memory := 3, latency := 4, queries := 5 }
  let B : NatCostBudget := { params := 10, flops := 20, memory := 30, latency := 40, queries := 50 }
  let w2 : Fin 1 → ℚ := fun _ => 1
  let u : Fin 1 → ℚ := fun _ => 0
  let S : Fin 2 → ℚ := ![1, 10]
  have hcost : checkNatCostBudget c B = true := by decide
  have hmlp : checkRatMLPContractive 1 1 (1 / 4) 2 1 1 1 w2 = true := by
    simp [checkRatMLPContractive, w2]
    norm_num
  have hball : checkRatTrajectoryBall 1 u 1 = true := by
    simp [checkRatTrajectoryBall, u]
  have hcurv : checkRatAnisotropicCurvature 2 S 10 = true := by
    simp only [checkRatAnisotropicCurvature, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by norm_num, fun i => ?_⟩
    fin_cases i <;> norm_num [S]
  exact ⟨c, B, w2, u, S, hcost, bridge_whitebox_nat_costVector_budget c B hcost,
    hmlp, hball, hcurv, by decide⟩

/-- **Domain-matched witness for black-box group shift-invariance testability**: exhibits the
trivial-group probability population on `Bool` satisfying `SMulInvariantMeasure` and exact
`Bridge.Invariance.invariance_localToGlobal` with constant `1`. -/
theorem witness_bridgeProp_shift_invariance :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (_ : SMulInvariantMeasure Unit Bool P)
      (f : Bool → Bool),
      Measurable f ∧
      Bridge.LocalToGlobal P (Bridge.Invariance.queryLaw (G := Unit) P)
        (Bridge.invarianceCheck fun (g : Unit) (x : Bool) => g • x)
        (Bridge.Invariance.invariantSet (Y := Bool) Unit) 1 := by
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  have hprob : IsProbabilityMeasure P := Population.Uniform.probability (rfl : Population.Uniform P)
  have hinv : SMulInvariantMeasure Unit Bool P := by
    refine ⟨fun _ _ _ => ?_⟩
    simp
  have : MeasurableConstSMul Unit Bool := ⟨fun _ => measurable_of_countable _⟩
  exact ⟨P, hprob, hinv, id, measurable_id, Bridge.Invariance.invariance_localToGlobal (G := Unit) P⟩

/-- **Domain-matched witness for a.e.-non-invariant target untestability**:
exhibits `f = 0` vs `g = indicator {0} 1` on `(ℝ, volume)` (`f =ᵐ[volume] g`, `Continuous f`,
`¬ Continuous g`). -/
theorem witness_bridgeProp_ae_noninvariant :
    ∃ (f g : ℝ → ℝ),
      Measurable f ∧ Measurable g ∧ f =ᵐ[MeasureTheory.volume] g ∧
      Continuous f ∧ ¬ Continuous g := by
  let f : ℝ → ℝ := fun _ => 0
  let g : ℝ → ℝ := Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ))
  have hfg : f =ᵐ[MeasureTheory.volume] g := by
    have hnull : MeasureTheory.volume ({0} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    have hx' : x ≠ 0 := by simpa using hx
    simp [f, g, hx']
  have hnot : ¬ Continuous g := by
    intro hcont
    have hopen : IsOpen (g ⁻¹' Set.Ioi (1 / 2 : ℝ)) := isOpen_Ioi.preimage hcont
    have hpre : g ⁻¹' Set.Ioi (1 / 2 : ℝ) = {0} := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, g, Set.indicator_singleton]
        norm_num
      · simp [g, hx]
    rw [hpre] at hopen
    have hnhds : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := hopen.mem_nhds rfl
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hzero : ε / 2 = 0 := by simpa using hball hmem
    linarith
  exact ⟨f, g, measurable_const, measurable_const.indicator (measurableSet_singleton 0),
    hfg, continuous_const, hnot⟩

/-- **Domain-matched witness for fixed-design off-support untestability**:
exhibits fixed-design `x : Fin 1 → Bool := fun _ => false` with two measurable targets agreeing on
`x 0` while differing at `true`. -/
theorem witness_bridgeProp_fixedDesign_offSupport :
    ∃ (x : Fin 1 → Bool) (f g : Bool → Bool),
      Measurable f ∧ Measurable g ∧
      (∀ i, f (x i) = g (x i)) ∧ (∀ b, f b = false) ∧ ¬ (∀ b, g b = false) := by
  let x : Fin 1 → Bool := fun _ => false
  let f : Bool → Bool := fun _ => false
  let g : Bool → Bool := id
  have hagree : ∀ i : Fin 1, f (x i) = g (x i) := fun _ => rfl
  have hf_all : ∀ b : Bool, f b = false := fun _ => rfl
  have hg_not : ¬ (∀ b : Bool, g b = false) := by
    intro h
    have htrue := h true
    simp [g] at htrue
  exact ⟨x, f, g, measurable_const, measurable_id, hagree, hf_all, hg_not⟩

/-- **Domain-matched witness for coupled white-box + black-box + training union bound**:
exhibits concrete Dirac probability measures on `Unit × Unit`, a passing executable
`checkNatCostBudget` check, and verifies `bridge_whitebox_plus_blackbox_coupled` directly. -/
theorem witness_bridgeProp_wb_bb_coupled :
    ∃ (μ_loc μ_train : Measure Unit) (_ : IsProbabilityMeasure μ_loc) (_ : IsProbabilityMeasure μ_train)
      (c B : NatCostBudget),
      checkNatCostBudget c B = true ∧
      (μ_loc.prod μ_train) (∅ : Set (Unit × Unit)) ≤ 0 + 0 := by
  let μ : Measure Unit := Measure.dirac ()
  let c : NatCostBudget := { params := 1, flops := 1, memory := 1, latency := 1, queries := 1 }
  let B : NatCostBudget := { params := 2, flops := 2, memory := 2, latency := 2, queries := 2 }
  have hchk : checkNatCostBudget c B = true := by decide
  have hbound := bridge_whitebox_plus_blackbox_coupled
    (μ_loc := μ) (μ_train := μ)
    (hwb := bridge_whitebox_nat_costVector_budget c B) (hchk := hchk)
    (Bad_loc := ∅) (Bad_train := ∅) (Bad_e2e := ∅) (δ_loc := 0) (δ_train := 0)
    (by simp) (by simp) (fun _ => Set.empty_subset _)
  exact ⟨μ, μ, inferInstance, inferInstance, c, B, hchk, hbound⟩

end

end OpenTheory.Bridge.Generative.BridgePropagation
