import Assumptions.Learner.Architecture
import Assumptions.World.Task
import Objects.Architecture.Cut
import Objects.Setup
import Problems.Dominance
import Problems.Guarantees
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Universal Linear-Readout Capacity and Rank Lower Bounds (`Theorems/Approximation/LinearReadoutRank.lean`)

Task-agnostic upward lift of the linear-readout width lower bounds from `ModArithArchitectures`,
generalized to arbitrary input spaces `X`, finite label sets `Y`, and arbitrary architectures
admitting a linear-head representation factorization (`Objects.Architecture.RepFactorization`):

1. **General Rank Lower Bound (`linear_readout_finrank_lower_bound`)**: if a predictor
   `x ↦ ∑ j : Fin m, U c j * h x j` realizes target score function `T : X → (Y → ℝ)` over `X`,
   then `Module.finrank ℝ (Submodule.span ℝ (Set.range T)) ≤ m`.
2. **Constant-Off-Target Logit Lower Bound (`linear_readout_rank_lower_bound`)**: for ANY
   surjective target `target : X → Y` and ANY constant-off-target scores
   `if c = target x then α else β` with `α ≠ β` and `α + (|Y| - 1) * β ≠ 0`, exact realization
   through an `m`-dimensional linear readout forces `Fintype.card Y ≤ m`.
3. **One-Hot, Centered-Logit & Zero-Squared-Loss Corollaries**:
   * `linear_readout_rank_lower_bound_oneHot` (`β = 0, α ≠ 0` → `|Y| ≤ m`);
   * `linear_readout_rank_lower_bound_centered` (unconditional for ANY `α ≠ β`, including zero-sum
     centered logits `α + (|Y| - 1) * β = 0` → `|Y| - 1 ≤ m`);
   * `linear_readout_rank_lower_bound_zero_sqLoss` (zero squared one-hot loss → `|Y| ≤ m`);
   * `repFactorization_linearHead_rank_lower_bound` (grounded on `Objects.Architecture.RepFactorization`).
4. **Canonical `Problems.TheoremFamily` Exports & Kernel-Checked `Problems.Dominates` Edges**:
   `linearReadoutFinrankFamily`, `linearReadoutConstantOffTargetFamily`, `linearReadoutOneHotFamily`,
   `linearReadoutZeroSqLossFamily`, `linearReadoutCenteredFamily`, with proved dominance chain
   `linearReadoutFinrankFamily ⪰ linearReadoutConstantOffTargetFamily ⪰ linearReadoutOneHotFamily ⪰ linearReadoutZeroSqLossFamily`.
-/

noncomputable section

open Finset
open OpenTheory.Objects OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World.Task
open OpenTheory.Assumptions.Learner.Architecture OpenTheory.Problems
open scoped BigOperators Classical

namespace OpenTheory.Theorems.Approximation

section CoreRankBounds

/-- **General Linear-Readout Rank Lower Bound**: any target score table `T : X → (Y → ℝ)` realized
through an `m`-dimensional linear readout `T x c = ∑ j : Fin m, U c j * h x j` must satisfy
`finrank ℝ (span ℝ (range T)) ≤ m`. -/
theorem linear_readout_finrank_lower_bound {X Y : Type*} {m : ℕ}
    (U : Y → Fin m → ℝ) (h : X → Fin m → ℝ) (T : X → (Y → ℝ))
    (hexact : ∀ x c, (∑ j : Fin m, U c j * h x j) = T x c) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range T)) ≤ m := by
  let cols : Fin m → (Y → ℝ) := fun j c => U c j
  have hsub : Submodule.span ℝ (Set.range T) ≤ Submodule.span ℝ (Set.range cols) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hmem : T x = ∑ j : Fin m, h x j • cols j := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
      rw [← hexact x c]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmem]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range cols)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range cols)
  have hle_span : Module.finrank ℝ (Submodule.span ℝ (Set.range T)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) :=
    Submodule.finrank_mono hsub
  have hle_cols : Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) ≤ m := by
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range cols))
        ≤ (Set.range cols).toFinset.card := finrank_span_le_card (Set.range cols)
      _ = Fintype.card (Set.range cols) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin m) := Fintype.card_range_le cols
      _ = m := Fintype.card_fin m
  exact hle_span.trans hle_cols

/-- Exact linear independence of the `|Y|` constant-off-target indicator rows
`c ↦ if c = y then α else β` in `Y → ℝ` whenever `α ≠ β` and `α + (|Y| - 1) * β ≠ 0`
(the exact invertibility condition of `(α - β) I + β J`). -/
theorem linearIndep_constantOffTarget_rows {Y : Type*} [Fintype Y] [DecidableEq Y]
    (α β : ℝ) (hne : α ≠ β) (hsum : α + ((Fintype.card Y : ℝ) - 1) * β ≠ 0) :
    LinearIndependent ℝ (fun y : Y => fun c : Y => if c = y then α else β) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have heval : ∀ c : Y, w c * (α - β) + β * (∑ y : Y, w y) = 0 := by
    intro c
    have hc := congrFun hw c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    have hsplit : (∑ y : Y, w y * (if c = y then α else β)) =
        w c * (α - β) + β * (∑ y : Y, w y) := by
      have hpt : ∀ y : Y,
          w y * (if c = y then α else β) =
            (if y = c then w y * (α - β) else 0) + β * w y := by
        intro y
        by_cases hyc : y = c
        · subst hyc; simp; ring
        · have hcy : c ≠ y := Ne.symm hyc
          simp [hyc, hcy]; ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
      simp
    linarith
  have hS : (∑ y : Y, w y) = 0 := by
    have htot : (∑ c : Y, (w c * (α - β) + β * (∑ y : Y, w y))) = 0 := by
      simp [heval]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at htot
    have hfac : (∑ y : Y, w y) * (α + ((Fintype.card Y : ℝ) - 1) * β) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_right hsum
  intro c
  have hc := heval c
  rw [hS, mul_zero, add_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hne)

/-- For any surjective `target : X → Y`, the range of `x ↦ (fun c => if c = target x then α else β)`
has exact `ℝ`-span dimension `Fintype.card Y` whenever `α ≠ β` and `α + (|Y| - 1) * β ≠ 0`. -/
theorem finrank_span_constantOffTarget_eq {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {target : X → Y} (hsurj : Function.Surjective target) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((Fintype.card Y : ℝ) - 1) * β ≠ 0) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun x : X => fun c : Y => if c = target x then α else β)) =
      Fintype.card Y := by
  let rows : Y → (Y → ℝ) := fun y c => if c = y then α else β
  have hrange :
      Set.range (fun x : X => fun c : Y => if c = target x then α else β) = Set.range rows := by
    ext v
    simp only [Set.mem_range, rows]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨target x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, rfl⟩
  rw [hrange]
  exact finrank_span_eq_card (linearIndep_constantOffTarget_rows α β hne hsum)

/-- **Universal Linear-Readout Width Lower Bound (`|Y| ≤ m`)**: any model whose scores factor
through an `m`-dimensional linear readout `f x c = ∑ j : Fin m, U c j * h x j` and realizes
exact constant-off-target logits `if c = target x then α else β` for a surjective target
`target : X → Y` with `α ≠ β` and `α + (|Y| - 1) * β ≠ 0` must have readout width
`Fintype.card Y ≤ m`. -/
theorem linear_readout_rank_lower_bound {X Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    {target : X → Y} (hsurj : Function.Surjective target)
    (U : Y → Fin m → ℝ) (h : X → Fin m → ℝ) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((Fintype.card Y : ℝ) - 1) * β ≠ 0)
    (hexact : ∀ x c, (∑ j : Fin m, U c j * h x j) = if c = target x then α else β) :
    Fintype.card Y ≤ m := by
  have hrank :=
    linear_readout_finrank_lower_bound U h
      (fun x c => if c = target x then α else β) hexact
  rwa [finrank_span_constantOffTarget_eq hsurj α β hne hsum] at hrank

/-- Scaled one-hot specialization (`β = 0, α ≠ 0`): exact scaled indicator logits for any
surjective target `target : X → Y` force `Fintype.card Y ≤ m`. -/
theorem linear_readout_rank_lower_bound_oneHot {X Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    {target : X → Y} (hsurj : Function.Surjective target)
    (U : Y → Fin m → ℝ) (h : X → Fin m → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hexact : ∀ x c, (∑ j : Fin m, U c j * h x j) = if c = target x then α else 0) :
    Fintype.card Y ≤ m :=
  linear_readout_rank_lower_bound hsurj U h α 0 hα (by simpa using hα) hexact

/-- **Unconditional Centered-Logit Lower Bound (`|Y| - 1 ≤ m`)**: for ANY `α ≠ β` (including
zero-sum centered logits `α + (|Y| - 1) * β = 0`) and any surjective `target : X → Y`, exact
realization through an `m`-dimensional linear readout forces `Fintype.card Y - 1 ≤ m`. -/
theorem linear_readout_rank_lower_bound_centered {X Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}
    {target : X → Y} (hsurj : Function.Surjective target)
    (U : Y → Fin m → ℝ) (h : X → Fin m → ℝ) (α β : ℝ) (hne : α ≠ β)
    (hexact : ∀ x c, (∑ j : Fin m, U c j * h x j) = if c = target x then α else β) :
    Fintype.card Y - 1 ≤ m := by
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    obtain ⟨x₀, hx₀⟩ := hsurj y₀
    let nonBase : Type _ := {y : Y // y ≠ y₀}
    let diffs : nonBase → (Y → ℝ) :=
      fun y c => (if c = y.1 then α else β) - (if c = y₀ then α else β)
    let cols : Fin m → (Y → ℝ) := fun j c => U c j
    have hli : LinearIndependent ℝ diffs := by
      rw [Fintype.linearIndependent_iff]
      intro w hw y₁
      have hc := congrFun hw y₁.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, diffs] at hc
      have hpt : ∀ y : nonBase,
          w y * ((if y₁.1 = y.1 then α else β) - (if y₁.1 = y₀ then α else β)) =
            if y = y₁ then w y₁ * (α - β) else 0 := by
        intro y
        have hy0 : y₁.1 ≠ y₀ := y₁.2
        simp only [hy0, ↓reduceIte]
        by_cases hEq : y = y₁
        · subst hEq; simp
        · have hval : y₁.1 ≠ y.1 := fun h => hEq (Subtype.ext h.symm)
          simp [hEq, hval]
      simp_rw [hpt] at hc
      rw [Finset.sum_ite_eq'] at hc
      simp only [Finset.mem_univ, ↓reduceIte] at hc
      exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hne)
    have hsub : Submodule.span ℝ (Set.range diffs) ≤ Submodule.span ℝ (Set.range cols) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      obtain ⟨xy, hxy⟩ := hsurj y.1
      have hmem : diffs y = ∑ j : Fin m, (h xy j - h x₀ j) • cols j := by
        funext c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diffs, cols]
        have h1 := hexact xy c
        have h2 := hexact x₀ c
        rw [hxy] at h1
        rw [hx₀] at h2
        rw [← h1, ← h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmem]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hcard_nz : Fintype.card nonBase = Fintype.card Y - 1 := by
      simp [nonBase, Fintype.card_subtype_compl]
    have hcard_diffs :
        Fintype.card Y - 1 = Module.finrank ℝ (Submodule.span ℝ (Set.range diffs)) := by
      rw [finrank_span_eq_card hli, hcard_nz]
    have hle_span : Module.finrank ℝ (Submodule.span ℝ (Set.range diffs)) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) :=
      Submodule.finrank_mono hsub
    have hle_cols : Module.finrank ℝ (Submodule.span ℝ (Set.range cols)) ≤ m := by
      calc Module.finrank ℝ (Submodule.span ℝ (Set.range cols))
          ≤ (Set.range cols).toFinset.card := finrank_span_le_card (Set.range cols)
        _ = Fintype.card (Set.range cols) := Set.toFinset_card _
        _ ≤ Fintype.card (Fin m) := Fintype.card_range_le cols
        _ = m := Fintype.card_fin m
    omega
  · have h0 : Fintype.card Y = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hY)
    simp [h0]

/-- Squared one-hot loss `(1 / 2) ∑ c, (logits c - 1_{c = y})²` on any finite label set `Y`. -/
def sqOneHotScoreLoss {Y : Type*} [Fintype Y] [DecidableEq Y] (logits : Y → ℝ) (y : Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : Y, (logits c - if c = y then 1 else 0) ^ 2

/-- Zero squared one-hot loss across all inputs `x : X` for a surjective target `target : X → Y`
forces linear-readout width `Fintype.card Y ≤ m`. -/
theorem linear_readout_rank_lower_bound_zero_sqLoss {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m : ℕ} {target : X → Y} (hsurj : Function.Surjective target)
    (U : Y → Fin m → ℝ) (h : X → Fin m → ℝ)
    (hzero : ∀ x : X, sqOneHotScoreLoss (fun c => ∑ j : Fin m, U c j * h x j) (target x) = 0) :
    Fintype.card Y ≤ m := by
  refine linear_readout_rank_lower_bound_oneHot hsurj U h 1 one_ne_zero fun x c => ?_
  have hloss := hzero x
  unfold sqOneHotScoreLoss at hloss
  have hsum0 : ∑ c' : Y,
      ((∑ j : Fin m, U c' j * h x j) - if c' = target x then 1 else 0) ^ 2 = 0 :=
    (mul_eq_zero.mp hloss).resolve_left (by norm_num)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => sq_nonneg _)).mp hsum0 c
    (Finset.mem_univ c)
  have hdiff : (∑ j : Fin m, U c j * h x j) - (if c = target x then 1 else 0) = 0 :=
    sq_eq_zero_iff.mp hterm0
  linarith

end CoreRankBounds

/-! ## Spine Grounding onto `RepFactorization`, `Objects.Setup` & `Problems.TheoremFamily` -/

section SpineGrounding

/-- Predicate certifying that a model `model : Θ → X → (Y → ℝ)` admits a linear-head
representation factorization (`Objects.Architecture.RepFactorization`) of intermediate dimension `m`. -/
def HasLinearReadoutFactorization {Θ X Y : Type*} (m : ℕ) (model : Θ → X → (Y → ℝ)) : Prop :=
  ∃ (fac : RepFactorization Θ X (Fin m → ℝ) (Y → ℝ) model),
    ∀ θ, ∃ U : Y → Fin m → ℝ, ∀ z c, fac.head θ z c = ∑ j : Fin m, U c j * z j

theorem HasLinearReadoutFactorization.hasRepFactorization {Θ X Y : Type*} {m : ℕ}
    {model : Θ → X → (Y → ℝ)} (h : HasLinearReadoutFactorization m model) :
    HasRepFactorization (Fin m → ℝ) model :=
  ⟨h.choose⟩

/-- **Grounded `RepFactorization` Rank Lower Bound**: if `model` factors linearly through
`Fin m → ℝ` and some parameter `θ` realizes target score table `T : X → (Y → ℝ)`, then
`finrank ℝ (span ℝ (range T)) ≤ m`. -/
theorem repFactorization_linearHead_finrank_lower_bound {Θ X Y : Type*} {m : ℕ}
    {model : Θ → X → (Y → ℝ)} (hfac : HasLinearReadoutFactorization m model)
    {T : X → (Y → ℝ)} (hreal : Realizes model T) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range T)) ≤ m := by
  obtain ⟨fac, hhead⟩ := hfac
  obtain ⟨θ, hθ⟩ := hreal
  obtain ⟨U, hU⟩ := hhead θ
  refine linear_readout_finrank_lower_bound U (fac.featureMap θ) T fun x c => ?_
  have heq := congrFun (congrFun hθ x) c
  rw [← hU (fac.featureMap θ x) c, congrFun (fac.factor_eq θ x) c, heq]

/-- **Grounded `RepFactorization` Constant-Off-Target Lower Bound**: if `model` factors linearly
through `Fin m → ℝ` and realizes constant-off-target logits for a surjective `target : X → Y`
with `α ≠ β` and `α + (|Y| - 1) * β ≠ 0`, then `Fintype.card Y ≤ m`. -/
theorem repFactorization_linearHead_rank_lower_bound {Θ X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m : ℕ} {model : Θ → X → (Y → ℝ)} (hfac : HasLinearReadoutFactorization m model)
    {target : X → Y} (hsurj : Function.Surjective target) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((Fintype.card Y : ℝ) - 1) * β ≠ 0)
    (hreal : Realizes model (fun x c => if c = target x then α else β)) :
    Fintype.card Y ≤ m := by
  have hrank := repFactorization_linearHead_finrank_lower_bound hfac hreal
  rwa [finrank_span_constantOffTarget_eq hsurj α β hne hsum] at hrank

/-- **Grounded `RepFactorization` Centered-Logit Lower Bound (`|Y| - 1 ≤ m`)** for ANY `α ≠ β`. -/
theorem repFactorization_linearHead_centered_lower_bound {Θ X Y : Type*} [Fintype Y]
    [DecidableEq Y] {m : ℕ} {model : Θ → X → (Y → ℝ)} (hfac : HasLinearReadoutFactorization m model)
    {target : X → Y} (hsurj : Function.Surjective target) (α β : ℝ) (hne : α ≠ β)
    (hreal : Realizes model (fun x c => if c = target x then α else β)) :
    Fintype.card Y - 1 ≤ m := by
  obtain ⟨fac, hhead⟩ := hfac
  obtain ⟨θ, hθ⟩ := hreal
  obtain ⟨U, hU⟩ := hhead θ
  refine linear_readout_rank_lower_bound_centered hsurj U (fac.featureMap θ) α β hne fun x c => ?_
  have heq := congrFun (congrFun hθ x) c
  rw [← hU (fac.featureMap θ x) c, congrFun (fac.factor_eq θ x) c, heq]

variable {X Y Θ U T D : Type*} [Zero T] [Fintype Y] [DecidableEq Y]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace D]

/-- Canonical `TheoremFamily`: general `finrank` lower bound for linear-readout setups. -/
def linearReadoutFinrankFamily (m : ℕ) (scoreTarget : X → (Y → ℝ)) :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := {s | HasLinearReadoutFactorization m s.model ∧ Realizes s.model scoreTarget}
  conclusion := fun _ => Module.finrank ℝ (Submodule.span ℝ (Set.range scoreTarget)) ≤ m
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hs => repFactorization_linearHead_finrank_lower_bound hs.1 hs.2

/-- Canonical `TheoremFamily`: constant-off-target linear-readout capacity lower bound `|Y| ≤ m`. -/
def linearReadoutConstantOffTargetFamily (m : ℕ) (target : X → Y) (hsurj : Function.Surjective target)
    (α β : ℝ) (hne : α ≠ β) (hsum : α + ((Fintype.card Y : ℝ) - 1) * β ≠ 0) :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := {s | HasLinearReadoutFactorization m s.model ∧
      Deterministic s.world.task target ∧
      Realizes s.model (fun x c => if c = target x then α else β)}
  conclusion := fun _ => Fintype.card Y ≤ m
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hs =>
    repFactorization_linearHead_rank_lower_bound hs.1 hsurj α β hne hsum hs.2.2

/-- Canonical `TheoremFamily`: scaled one-hot linear-readout capacity lower bound `|Y| ≤ m`. -/
def linearReadoutOneHotFamily (m : ℕ) (target : X → Y) (hsurj : Function.Surjective target)
    (α : ℝ) (hα : α ≠ 0) :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := {s | HasLinearReadoutFactorization m s.model ∧
      Deterministic s.world.task target ∧
      Realizes s.model (fun x c => if c = target x then α else 0)}
  conclusion := fun _ => Fintype.card Y ≤ m
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hs =>
    repFactorization_linearHead_rank_lower_bound hs.1 hsurj α 0 hα (by simpa using hα) hs.2.2

/-- Canonical `TheoremFamily`: zero squared one-hot loss forces linear-readout width `|Y| ≤ m`. -/
def linearReadoutZeroSqLossFamily (m : ℕ) (target : X → Y) (hsurj : Function.Surjective target) :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := {s | HasLinearReadoutFactorization m s.model ∧
      Deterministic s.world.task target ∧
      ∃ θ : Θ, ∀ x : X, sqOneHotScoreLoss (s.model θ x) (target x) = 0}
  conclusion := fun _ => Fintype.card Y ≤ m
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun s hs => by
    obtain ⟨hfac, _, θ, hzero⟩ := hs
    obtain ⟨fac, hhead⟩ := hfac
    obtain ⟨Umat, hU⟩ := hhead θ
    refine linear_readout_rank_lower_bound_zero_sqLoss hsurj Umat (fac.featureMap θ) fun x => ?_
    have hfun : (fun c => ∑ j : Fin m, Umat c j * fac.featureMap θ x j) = s.model θ x := by
      funext c
      rw [← hU (fac.featureMap θ x) c, ← congrFun (fac.factor_eq θ x) c]
    rw [hfun]
    exact hzero x

/-- Canonical `TheoremFamily`: unconditional centered-logit lower bound `|Y| - 1 ≤ m`. -/
def linearReadoutCenteredFamily (m : ℕ) (target : X → Y) (hsurj : Function.Surjective target)
    (α β : ℝ) (hne : α ≠ β) :
    TheoremFamily (Setup X Y (Y → ℝ) Θ U T D) where
  region := {s | HasLinearReadoutFactorization m s.model ∧
      Deterministic s.world.task target ∧
      Realizes s.model (fun x c => if c = target x then α else β)}
  conclusion := fun _ => Fintype.card Y - 1 ≤ m
  family := .approximation
  signature := {
    observable := .resourceTradeoff
    operator := .valueBound
    quantifier := .deterministic
    modality := .lower
  }
  proved := fun _ hs =>
    repFactorization_linearHead_centered_lower_bound hs.1 hsurj α β hne hs.2.2

/-- **Kernel-checked dominance edge**: the general `finrank` lower bound dominates the
constant-off-target lower bound (fewer assumptions — drops `Deterministic` — and identical
conclusion via `finrank_span_constantOffTarget_eq`). -/
theorem linearReadoutFinrank_dominates_constantOffTarget (m : ℕ) (target : X → Y)
    (hsurj : Function.Surjective target) (α β : ℝ)
    (hne : α ≠ β) (hsum : α + ((Fintype.card Y : ℝ) - 1) * β ≠ 0) :
    Dominates
      (linearReadoutFinrankFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D) m
        (fun x c => if c = target x then α else β)).toClaimSpec
      (linearReadoutConstantOffTargetFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D)
        m target hsurj α β hne hsum).toClaimSpec := by
  refine ⟨fun s hs => ⟨hs.1, hs.2.2⟩, fun _ _ h => ?_⟩
  dsimp only [linearReadoutFinrankFamily, linearReadoutConstantOffTargetFamily] at h ⊢
  rwa [finrank_span_constantOffTarget_eq hsurj α β hne hsum] at h

/-- **Kernel-checked dominance edge**: constant-off-target dominates scaled one-hot (`β = 0`). -/
theorem linearReadoutConstantOffTarget_dominates_oneHot (m : ℕ) (target : X → Y)
    (hsurj : Function.Surjective target) (α : ℝ) (hα : α ≠ 0) :
    Dominates
      (linearReadoutConstantOffTargetFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D)
        m target hsurj α 0 hα (by simpa using hα)).toClaimSpec
      (linearReadoutOneHotFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D)
        m target hsurj α hα).toClaimSpec :=
  ⟨fun _ hs => hs, fun _ _ h => h⟩

/-- **Kernel-checked dominance edge**: unit one-hot (`α = 1`) dominates zero squared one-hot loss. -/
theorem linearReadoutOneHot_dominates_zeroSqLoss (m : ℕ) (target : X → Y)
    (hsurj : Function.Surjective target) :
    Dominates
      (linearReadoutOneHotFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D)
        m target hsurj 1 one_ne_zero).toClaimSpec
      (linearReadoutZeroSqLossFamily (X := X) (Y := Y) (Θ := Θ) (U := U) (T := T) (D := D)
        m target hsurj).toClaimSpec := by
  refine ⟨fun s hs => ?_, fun _ _ h => h⟩
  obtain ⟨hfac, hdet, θ, hzero⟩ := hs
  refine ⟨hfac, hdet, θ, funext fun x => funext fun c => ?_⟩
  have hloss := hzero x
  unfold sqOneHotScoreLoss at hloss
  have hsum0 : ∑ c' : Y, (s.model θ x c' - if c' = target x then 1 else 0) ^ 2 = 0 :=
    (mul_eq_zero.mp hloss).resolve_left (by norm_num)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => sq_nonneg _)).mp hsum0 c
    (Finset.mem_univ c)
  have hdiff : s.model θ x c - (if c = target x then 1 else 0) = 0 := sq_eq_zero_iff.mp hterm0
  linarith

end SpineGrounding

end OpenTheory.Theorems.Approximation
