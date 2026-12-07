import Objects.Objective.LossAtom
import Objects.Architecture.EuclideanPack
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Compositional Deep-Learning Objective Grammar (`Objects/Objective/Combinators.lean`)

Layer 2 (`formal/core/Objects/Objective/`) typed regularization atoms `RegAtom Θ`, compositional
deep-learning objective grammar `ObjectiveExpr Θ`, and `DecoupledObjective`, replacing tag-only
shells with **exact semantic evaluation `ObjectiveExpr.eval : ObjectiveExpr Θ → Θ → EReal`**
across all 8 combinators:

1. `expected`: expected population loss `θ ↦ ∫⁻ z, l(f_θ(z.1), z.2) dρ` (signed-safe via pos/neg
   split in `EReal` when `¬ loss.isNonneg`),
2. `empirical`: finite-sample empirical average (explicitly guarded at `n = 0`),
3. `addReg`: additive nonnegative regularization `base(θ) + λ * reg(θ)` (`λ : ℝ≥0`),
4. `variationalELBO`: negative `β`-ELBO `E_{x ~ ρ}[E_{z ~ enc φ x}[recon θ x z] + β * KL(enc φ x ‖ prior)]`,
5. `scoreMatch`: weighted denoising / diffusion score matching,
6. `contrastiveInfoNCE`: multi-negative contrastive InfoNCE with temperature `τ > 0`,
7. `worstGroup`: group-DRO worst-group envelope `⨆ g, (groups g).eval θ`,
8. `saddle`: two-player minimax primal envelope `⨆ θ₂ ∈ D₂, payoff θ₁ θ₂`.

Every syntactic classifier (`isNonneg`, `IsStructurallyNonneg`, `isRegularized`, `isMinimax`,
`isVariational`, `depth`) is backed by kernel-proved semantic soundness theorems, alongside
weak minimax duality (`saddle_weak_duality`), `variationalELBO` NLL upper bounds
(`variationalELBO_ge_nll_pointwise`, `variationalELBO_ge_expected_nll`), InfoNCE nonnegativity,
and decoupled surrogate/evaluation bounds (`DecoupledObjective`).
-/

noncomputable section

open Spec TorchLean MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Matrix

namespace OpenTheory.Objects.Objective

/-- Typed parameter/prior regularization atoms (all provably nonnegative in `ℝ≥0∞`). -/
inductive RegAtom : Type → Type 1 where
  | l2 {E : Type} [Norm E] : RegAtom E
  | l1 {ι : Type} [Fintype ι] : RegAtom (ι → ℝ)
  | tensorPackL2 (ps : List Shape) : RegAtom (TensorPack ℝ ps)
  | tensorPackL1 (ps : List Shape) : RegAtom (TensorPack ℝ ps)
  | nuclearNorm (m n : ℕ) : RegAtom (Matrix (Fin m) (Fin n) ℝ)
  | klPrior {Z : Type} [MeasurableSpace Z] (prior : Measure Z) : RegAtom (Measure Z)
  | custom {Θ : Type} (penalty : Θ → ℝ≥0∞) : RegAtom Θ

namespace RegAtom

/-- Exact `ℝ≥0∞`-valued evaluation of `RegAtom` (nonnegative by construction). -/
def eval : {Θ : Type} → RegAtom Θ → Θ → ℝ≥0∞
  | _, @RegAtom.l2 _ _, θ => ENNReal.ofReal ((1 / 2 : ℝ) * ‖θ‖ ^ 2)
  | _, @RegAtom.l1 _ _, θ => ENNReal.ofReal (∑ i, |θ i|)
  | _, .tensorPackL2 _, p => ENNReal.ofReal ((1 / 2 : ℝ) * ‖p‖ ^ 2)
  | _, .tensorPackL1 ps, p =>
      ENNReal.ofReal
        (∑ c : Objects.Architecture.PackCoord ps, |Objects.Architecture.packCoordGet p c|)
  | _, .nuclearNorm _ _, A =>
      let hGram : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
      ENNReal.ofReal (∑ i, Real.sqrt (hGram.eigenvalues i))
  | _, @RegAtom.klPrior _ _ prior, q => InformationTheory.klDiv q prior
  | _, .custom r, θ => r θ

theorem eval_l2_zero {E : Type} [SeminormedAddCommGroup E] :
    (RegAtom.l2 (E := E)).eval 0 = 0 := by
  simp [eval]

theorem eval_l1_zero {ι : Type} [Fintype ι] :
    (RegAtom.l1 (ι := ι)).eval 0 = 0 := by
  simp [eval]

theorem eval_tensorPackL2_zero (ps : List Shape) :
    (RegAtom.tensorPackL2 ps).eval 0 = 0 := by
  simp [eval]

theorem eval_tensorPackL1_zero (ps : List Shape) :
    (RegAtom.tensorPackL1 ps).eval 0 = 0 := by
  have h0 : ∀ c : Objects.Architecture.PackCoord ps,
      Objects.Architecture.packCoordGet (0 : TensorPack ℝ ps) c = 0 :=
    Objects.Architecture.packCoordGet_packZero
  simp [eval, h0]

theorem eval_klPrior_self {Z : Type} [MeasurableSpace Z] (prior : Measure Z)
    [SigmaFinite prior] : (RegAtom.klPrior prior).eval prior = 0 := by
  simp [eval]

theorem eval_custom {Θ : Type} (penalty : Θ → ℝ≥0∞) (θ : Θ) :
    (RegAtom.custom penalty).eval θ = penalty θ := rfl

end RegAtom

/-- Compositional deep-learning objective grammar over parameter space `Θ`.
Every combinator carries the exact mathematical inputs required for semantic evaluation into
`Θ → EReal`. -/
inductive ObjectiveExpr : Type → Type 1 where
  /-- Expected population loss: `θ ↦ ∫⁻ z, l(f_θ(z.1), z.2) dρ` (signed split via `EReal`). -/
  | expected {X Y O Θ : Type} [MeasurableSpace X] [MeasurableSpace Y]
      (ρ : Measure (X × Y)) (model : Θ → X → O) (loss : LossAtom O Y) : ObjectiveExpr Θ
  /-- Empirical sample average loss on `n` examples (explicitly guarded at `n = 0`). -/
  | empirical {X Y O Θ : Type} {n : ℕ}
      (sample : Fin n → X × Y) (model : Θ → X → O) (loss : LossAtom O Y) : ObjectiveExpr Θ
  /-- Additive regularization: `base(θ) + λ * reg(θ)` with `λ ≥ 0`. -/
  | addReg {Θ : Type} (base : ObjectiveExpr Θ) (reg : RegAtom Θ) (lam : ℝ≥0) : ObjectiveExpr Θ
  /-- Negative `β`-ELBO for latent-variable generative models:
      `(θ, φ) ↦ E_{x ~ ρ}[ E_{z ~ enc φ x}[recon θ x z] + β * KL(enc φ x ‖ prior) ]`. -/
  | variationalELBO {X Z Θ₁ Θ₂ : Type} [MeasurableSpace X] [MeasurableSpace Z]
      (ρ : Measure X) (prior : Measure Z)
      (recon : Θ₁ → X → Z → ℝ≥0∞) (enc : Θ₂ → Kernel X Z) (beta : ℝ≥0) :
      ObjectiveExpr (Θ₁ × Θ₂)
  /-- Weighted denoising / diffusion score matching:
      `θ ↦ ∫⁻ t, (∫⁻ x, ‖scoreNet θ t x - trueScore t x‖² dρ_t) dw(t)`. -/
  | scoreMatch {E Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
      (noisedLaw : ℝ → Measure E) (timeWeight : Measure ℝ)
      (scoreNet : Θ → ℝ → E → E) (trueScore : ℝ → E → E) : ObjectiveExpr Θ
  /-- Contrastive InfoNCE objective with `K` negatives and temperature `τ > 0`:
      `θ ↦ E_{(x, x⁺, x⁻)}[ log(exp(s⁺/τ) + ∑_k exp(s_k⁻/τ)) - s⁺/τ ]`. -/
  | contrastiveInfoNCE {X E Θ : Type} [MeasurableSpace X]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℕ)
      (pairLaw : Measure (X × X × (Fin K → X)))
      (encoder : Θ → X → E) (temperature : ℝ) (hτ : 0 < temperature) : ObjectiveExpr Θ
  /-- Worst-group (group-DRO) minimax objective: `θ ↦ ⨆ g : G, (groups g).eval θ`. -/
  | worstGroup {G Θ : Type} (groups : G → ObjectiveExpr Θ) : ObjectiveExpr Θ
  /-- Two-player minimax saddle objective: primal envelope `θ₁ ↦ ⨆ θ₂ ∈ D₂, payoff θ₁ θ₂`. -/
  | saddle {Θ₁ Θ₂ : Type} (domain₁ : Set Θ₁) (domain₂ : Set Θ₂)
      (payoff : Θ₁ → Θ₂ → EReal) : ObjectiveExpr Θ₁

namespace ObjectiveExpr

/-- `EReal`-safe integral of a pointwise `LossAtom`: equals `∫⁻ (evalENN) dρ` for all nonnegative
atoms, and `∫⁻ pos - ∫⁻ neg` for signed losses such as raw `LossAtom.poisson`. -/
def expectedLossEval {X Y O : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (loss : LossAtom O Y) (pred : X → O) : EReal :=
  if loss.isNonneg then
    ((∫⁻ z, loss.evalENN (pred z.1) z.2 ∂ρ : ℝ≥0∞) : EReal)
  else
    ((∫⁻ z, ENNReal.ofReal (loss.evalReal (pred z.1) z.2) ∂ρ : ℝ≥0∞) : EReal) -
    ((∫⁻ z, ENNReal.ofReal (-(loss.evalReal (pred z.1) z.2)) ∂ρ : ℝ≥0∞) : EReal)

/-- Real semantic evaluation of every `ObjectiveExpr Θ` as a functional `Θ → EReal`. -/
def eval : {Θ : Type} → ObjectiveExpr Θ → Θ → EReal
  | _, @ObjectiveExpr.expected _ _ _ _ _ _ ρ model loss, θ =>
      expectedLossEval ρ loss (model θ)
  | _, @ObjectiveExpr.empirical _ _ _ _ n sample model loss, θ =>
      if n = 0 then 0
      else if loss.isNonneg then
        ((((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, loss.evalENN (model θ (sample i).1) (sample i).2) : ℝ≥0∞) : EReal)
      else
        ((((n : ℝ)⁻¹ * ∑ i : Fin n, loss.evalReal (model θ (sample i).1) (sample i).2) : ℝ) : EReal)
  | _, .addReg base reg lam, θ =>
      base.eval θ + (((lam : ℝ≥0∞) * reg.eval θ : ℝ≥0∞) : EReal)
  | _, @ObjectiveExpr.variationalELBO _ _ _ _ _ _ ρ prior recon enc beta, (θ, φ) =>
      ((∫⁻ x, (∫⁻ z, recon θ x z ∂(enc φ x) +
               (beta : ℝ≥0∞) * InformationTheory.klDiv (enc φ x) prior) ∂ρ : ℝ≥0∞) : EReal)
  | _, @ObjectiveExpr.scoreMatch _ _ _ _ _ noisedLaw timeWeight scoreNet trueScore, θ =>
      ((∫⁻ t, (∫⁻ x, ENNReal.ofReal (‖scoreNet θ t x - trueScore t x‖ ^ 2) ∂(noisedLaw t))
          ∂timeWeight : ℝ≥0∞) : EReal)
  | _, @ObjectiveExpr.contrastiveInfoNCE _ _ _ _ _ _ K pairLaw encoder τ _, θ =>
      ((∫⁻ p, ENNReal.ofReal
          (Real.log (Real.exp (inner ℝ (encoder θ p.1) (encoder θ p.2.1) / τ) +
                     ∑ k : Fin K, Real.exp (inner ℝ (encoder θ p.1) (encoder θ (p.2.2 k)) / τ)) -
           inner ℝ (encoder θ p.1) (encoder θ p.2.1) / τ) ∂pairLaw : ℝ≥0∞) : EReal)
  | _, .worstGroup groups, θ => ⨆ g, (groups g).eval θ
  | _, .saddle _ domain₂ payoff, θ₁ => ⨆ θ₂ ∈ domain₂, payoff θ₁ θ₂

/-! ### Syntactic Classifiers & Combinator Depth -/

/-- Syntactic combinator depth (`addReg` strictly increments depth). -/
def depth : {Θ : Type} → ObjectiveExpr Θ → ℕ
  | _, .addReg base _ _ => base.depth + 1
  | _, _ => 1

/-- Computable syntactic nonnegativity classifier (conservative on `worstGroup`/`saddle`, which
require nonemptiness of their index/domain sets; see `IsStructurallyNonneg`). -/
def isNonneg : {Θ : Type} → ObjectiveExpr Θ → Bool
  | _, @ObjectiveExpr.expected _ _ _ _ _ _ _ _ l => l.isNonneg
  | _, @ObjectiveExpr.empirical _ _ _ _ _ _ _ l => l.isNonneg
  | _, .addReg base _ _ => base.isNonneg
  | _, @ObjectiveExpr.variationalELBO _ _ _ _ _ _ _ _ _ _ _ => true
  | _, @ObjectiveExpr.scoreMatch _ _ _ _ _ _ _ _ _ => true
  | _, @ObjectiveExpr.contrastiveInfoNCE _ _ _ _ _ _ _ _ _ _ _ => true
  | _, .worstGroup _ => false
  | _, .saddle _ _ _ => false

/-- Exact structural nonnegativity predicate handling arbitrary `worstGroup` index types and
`saddle` opponent domains cleanly. -/
def IsStructurallyNonneg : {Θ : Type} → ObjectiveExpr Θ → Prop
  | _, @ObjectiveExpr.expected _ _ _ _ _ _ _ _ l => l.isNonneg = true
  | _, @ObjectiveExpr.empirical _ _ _ _ _ _ _ l => l.isNonneg = true
  | _, .addReg base _ _ => base.IsStructurallyNonneg
  | _, @ObjectiveExpr.variationalELBO _ _ _ _ _ _ _ _ _ _ _ => True
  | _, @ObjectiveExpr.scoreMatch _ _ _ _ _ _ _ _ _ => True
  | _, @ObjectiveExpr.contrastiveInfoNCE _ _ _ _ _ _ _ _ _ _ _ => True
  | _, @ObjectiveExpr.worstGroup G _ groups => Nonempty G ∧ ∀ g, (groups g).IsStructurallyNonneg
  | _, .saddle _ domain₂ payoff => domain₂.Nonempty ∧ ∀ θ₁, ∀ θ₂ ∈ domain₂, 0 ≤ payoff θ₁ θ₂

/-- Whether the objective explicitly includes a parameter or KL prior regularizer. -/
def isRegularized : {Θ : Type} → ObjectiveExpr Θ → Bool
  | _, .addReg _ _ _ => true
  | _, @ObjectiveExpr.variationalELBO _ _ _ _ _ _ _ _ _ _ _ => true
  | _, _ => false

/-- Whether the objective is a minimax (group-DRO or two-player saddle) objective. -/
def isMinimax : {Θ : Type} → ObjectiveExpr Θ → Bool
  | _, .worstGroup _ => true
  | _, .saddle _ _ _ => true
  | _, .addReg base _ _ => base.isMinimax
  | _, _ => false

/-- Whether the objective is a variational or score-based generative objective. -/
def isVariational : {Θ : Type} → ObjectiveExpr Θ → Bool
  | _, @ObjectiveExpr.variationalELBO _ _ _ _ _ _ _ _ _ _ _ => true
  | _, @ObjectiveExpr.scoreMatch _ _ _ _ _ _ _ _ _ => true
  | _, .addReg base _ _ => base.isVariational
  | _, _ => false

/-! ### Mandatory Kernel-Proved Semantic Soundness Theorems -/

/-- `isNonneg = true` implies `IsStructurallyNonneg`. -/
theorem isStructurallyNonneg_of_isNonneg {Θ : Type} (e : ObjectiveExpr Θ)
    (h : e.isNonneg = true) : e.IsStructurallyNonneg := by
  induction e with
  | expected ρ model l => exact h
  | empirical sample model l => exact h
  | addReg base reg lam ih => exact ih h
  | variationalELBO _ _ _ _ _ => trivial
  | scoreMatch _ _ _ _ => trivial
  | contrastiveInfoNCE _ _ _ _ _ => trivial
  | worstGroup _ _ => simp [isNonneg] at h
  | saddle _ _ _ => simp [isNonneg] at h

/-- Semantic soundness of `IsStructurallyNonneg`: `e.eval θ ≥ 0` for all `θ`. -/
theorem eval_nonneg_of_structurallyNonneg {Θ : Type} (e : ObjectiveExpr Θ)
    (h : e.IsStructurallyNonneg) (θ : Θ) : 0 ≤ e.eval θ := by
  induction e with
  | expected ρ model l =>
      have hl : l.isNonneg = true := h
      simp only [eval, expectedLossEval, hl, ↓reduceIte]
      exact EReal.coe_ennreal_nonneg _
  | empirical sample model l =>
      have hl : l.isNonneg = true := h
      simp only [eval, hl, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact EReal.coe_ennreal_nonneg _
  | addReg base reg lam ih =>
      simp only [eval]
      exact add_nonneg (ih h θ) (EReal.coe_ennreal_nonneg _)
  | variationalELBO _ _ _ _ _ =>
      rcases θ with ⟨θ₁, θ₂⟩
      simp only [eval]
      exact EReal.coe_ennreal_nonneg _
  | scoreMatch _ _ _ _ =>
      simp only [eval]
      exact EReal.coe_ennreal_nonneg _
  | contrastiveInfoNCE _ _ _ _ _ =>
      simp only [eval]
      exact EReal.coe_ennreal_nonneg _
  | worstGroup groups ih =>
      obtain ⟨⟨g₀⟩, hgs⟩ := h
      exact (ih g₀ (hgs g₀) θ).trans (le_iSup (fun g => (groups g).eval θ) g₀)
  | saddle domain₁ domain₂ payoff =>
      obtain ⟨⟨θ₂, hθ₂⟩, hpay⟩ := h
      exact (hpay θ θ₂ hθ₂).trans (le_iSup₂ (f := fun a _ => payoff θ a) θ₂ hθ₂)

/-- Semantic soundness of `isNonneg`: `e.isNonneg = true` implies `0 ≤ e.eval θ` everywhere. -/
theorem eval_nonneg_of_isNonneg {Θ : Type} (e : ObjectiveExpr Θ)
    (h : e.isNonneg = true) (θ : Θ) : 0 ≤ e.eval θ :=
  eval_nonneg_of_structurallyNonneg e (isStructurallyNonneg_of_isNonneg e h) θ

/-- Nonnegativity immediately seals `⊥`: structurally nonnegative objectives never evaluate to `⊥`. -/
theorem eval_ne_bot_of_structurallyNonneg {Θ : Type} (e : ObjectiveExpr Θ)
    (h : e.IsStructurallyNonneg) (θ : Θ) : e.eval θ ≠ ⊥ := by
  intro hbot
  have hnn := eval_nonneg_of_structurallyNonneg e h θ
  rw [hbot] at hnn
  exact (not_le_of_gt (EReal.bot_lt_zero)) hnn

theorem eval_ne_bot_of_isNonneg {Θ : Type} (e : ObjectiveExpr Θ)
    (h : e.isNonneg = true) (θ : Θ) : e.eval θ ≠ ⊥ :=
  eval_ne_bot_of_structurallyNonneg e (isStructurallyNonneg_of_isNonneg e h) θ

private theorem isNonneg_of_isBounded01 {O Y : Type} (l : LossAtom O Y)
    (hb : l.isBounded01 = true) : l.isNonneg = true := by
  cases l <;> simp [LossAtom.isBounded01, LossAtom.isNonneg] at hb ⊢

/-- Expected loss under a `[0, 1]`-bounded `LossAtom` and probability measure is at most `1`. -/
theorem eval_le_one_expected_of_isBounded01 {X Y O Θ : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (model : Θ → X → O) (l : LossAtom O Y) (hb : l.isBounded01 = true) (θ : Θ) :
    (ObjectiveExpr.expected ρ model l).eval θ ≤ 1 := by
  have hnn : l.isNonneg = true := isNonneg_of_isBounded01 l hb
  simp only [eval, expectedLossEval, hnn, ↓reduceIte]
  rw [show (1 : EReal) = ((1 : ℝ≥0∞) : EReal) from rfl, EReal.coe_ennreal_le_coe_ennreal_iff]
  calc ∫⁻ z, l.evalENN (model θ z.1) z.2 ∂ρ
      ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂ρ :=
          lintegral_mono fun z => LossAtom.evalENN_le_one_of_isBounded01 l hb _ _
    _ = 1 := by simp

/-- Empirical loss on `n = 0` samples is explicitly guarded to `0`. -/
theorem eval_empirical_zero {X Y O Θ : Type}
    (sample : Fin 0 → X × Y) (model : Θ → X → O) (l : LossAtom O Y) (θ : Θ) :
    (ObjectiveExpr.empirical sample model l).eval θ = 0 := by
  simp [eval]

/-- Empirical loss under a `[0, 1]`-bounded `LossAtom` is at most `1` for every `n : ℕ`. -/
theorem eval_le_one_empirical_of_isBounded01 {X Y O Θ : Type} {n : ℕ}
    (sample : Fin n → X × Y) (model : Θ → X → O) (l : LossAtom O Y)
    (hb : l.isBounded01 = true) (θ : Θ) :
    (ObjectiveExpr.empirical sample model l).eval θ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    simp [eval]
  · have hnn : l.isNonneg = true := isNonneg_of_isBounded01 l hb
    simp only [eval, ite_eq_right hn, hnn, ↓reduceIte]
    rw [show (1 : EReal) = ((1 : ℝ≥0∞) : EReal) from rfl, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hsum : ∑ i : Fin n, l.evalENN (model θ (sample i).1) (sample i).2 ≤ (n : ℝ≥0∞) := by
      calc ∑ i : Fin n, l.evalENN (model θ (sample i).1) (sample i).2
          ≤ ∑ _i : Fin n, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun i _ => LossAtom.evalENN_le_one_of_isBounded01 l hb _ _
        _ = (n : ℝ≥0∞) := by simp
    calc (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, l.evalENN (model θ (sample i).1) (sample i).2
        ≤ (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) := mul_le_mul_right hsum _
      _ = 1 := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)

/-- Pointwise InfoNCE term `log(exp(s⁺/τ) + ∑_k exp(s_k⁻/τ)) - s⁺/τ` is unconditionally
nonnegative (so `ENNReal.ofReal` loses zero information). -/
theorem contrastiveInfoNCE_term_nonneg {K : ℕ} (sPos : ℝ) (sNeg : Fin K → ℝ) :
    0 ≤ Real.log (Real.exp sPos + ∑ k : Fin K, Real.exp (sNeg k)) - sPos := by
  have hsum_nn : 0 ≤ ∑ k : Fin K, Real.exp (sNeg k) :=
    Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
  have hle : Real.exp sPos ≤ Real.exp sPos + ∑ k : Fin K, Real.exp (sNeg k) := by linarith
  have hlog : sPos ≤ Real.log (Real.exp sPos + ∑ k : Fin K, Real.exp (sNeg k)) := by
    calc sPos = Real.log (Real.exp sPos) := (Real.log_exp sPos).symm
      _ ≤ Real.log (Real.exp sPos + ∑ k : Fin K, Real.exp (sNeg k)) :=
          Real.log_le_log (Real.exp_pos _) hle
  linarith

/-- Contrastive InfoNCE objective is nonnegative for any temperature `τ > 0`. -/
theorem contrastiveInfoNCE_nonneg {X E Θ : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℕ)
    (pairLaw : Measure (X × X × (Fin K → X))) (encoder : Θ → X → E)
    (τ : ℝ) (hτ : 0 < τ) (θ : Θ) :
    0 ≤ (ObjectiveExpr.contrastiveInfoNCE K pairLaw encoder τ hτ).eval θ :=
  eval_nonneg_of_isNonneg _ rfl θ

/-- Score-matching objective is unconditionally nonnegative. -/
theorem scoreMatch_nonneg {E Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (noisedLaw : ℝ → Measure E) (timeWeight : Measure ℝ)
    (scoreNet : Θ → ℝ → E → E) (trueScore : ℝ → E → E) (θ : Θ) :
    0 ≤ (ObjectiveExpr.scoreMatch noisedLaw timeWeight scoreNet trueScore).eval θ :=
  eval_nonneg_of_isNonneg _ rfl θ

/-- Variational `β`-ELBO objective is unconditionally nonnegative. -/
theorem variationalELBO_nonneg {X Z Θ₁ Θ₂ : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (ρ : Measure X) (prior : Measure Z)
    (recon : Θ₁ → X → Z → ℝ≥0∞) (enc : Θ₂ → Kernel X Z) (beta : ℝ≥0) (p : Θ₁ × Θ₂) :
    0 ≤ (ObjectiveExpr.variationalELBO ρ prior recon enc beta).eval p :=
  eval_nonneg_of_isNonneg _ rfl p

/-- Negative `β`-ELBO is monotone in the KL weight `β₁ ≤ β₂`. -/
theorem variationalELBO_mono_beta {X Z Θ₁ Θ₂ : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (ρ : Measure X) (prior : Measure Z)
    (recon : Θ₁ → X → Z → ℝ≥0∞) (enc : Θ₂ → Kernel X Z)
    {beta₁ beta₂ : ℝ≥0} (hβ : beta₁ ≤ beta₂) (p : Θ₁ × Θ₂) :
    (ObjectiveExpr.variationalELBO ρ prior recon enc beta₁).eval p ≤
      (ObjectiveExpr.variationalELBO ρ prior recon enc beta₂).eval p := by
  rcases p with ⟨θ, φ⟩
  simp only [eval, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine lintegral_mono fun x => add_le_add le_rfl ?_
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr hβ) _

/-- Negative `β`-ELBO always dominates the expected reconstruction loss. -/
theorem variationalELBO_ge_expected_recon {X Z Θ₁ Θ₂ : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (ρ : Measure X) (prior : Measure Z)
    (recon : Θ₁ → X → Z → ℝ≥0∞) (enc : Θ₂ → Kernel X Z) (beta : ℝ≥0) (θ : Θ₁) (φ : Θ₂) :
    ((∫⁻ x, ∫⁻ z, recon θ x z ∂(enc φ x) ∂ρ : ℝ≥0∞) : EReal) ≤
      (ObjectiveExpr.variationalELBO ρ prior recon enc beta).eval (θ, φ) := by
  simp only [eval, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact lintegral_mono fun x => le_self_add

/-- **Pointwise Variational NLL Upper Bound (ELBO inequality)**:
For any probability prior `prior`, variational posterior `q`, and normalized conditional likelihood
`lik : Z → ℝ` with `0 < lik z ≤ 1` and marginal likelihood `p_x = ∫ z, lik z ∂prior > 0`,
the negative log marginal likelihood `-log p_x` is bounded above by the negative ELBO
`E_{z ~ q}[-log lik z] + KL(q ‖ prior)` in `ℝ≥0∞`. -/
theorem variationalELBO_ge_nll_pointwise {Z : Type} [MeasurableSpace Z]
    (prior q : Measure Z) [IsProbabilityMeasure prior] [IsProbabilityMeasure q]
    (lik : Z → ℝ) (hlik_meas : Measurable lik)
    (hlik_pos : ∀ z, 0 < lik z) (hlik_le : ∀ z, lik z ≤ 1)
    (hpx_pos : 0 < ∫ z, lik z ∂prior) :
    ENNReal.ofReal (-Real.log (∫ z, lik z ∂prior)) ≤
      (∫⁻ z, ENNReal.ofReal (-Real.log (lik z)) ∂q) + InformationTheory.klDiv q prior := by
  set px : ℝ := ∫ z, lik z ∂prior
  have hlik_int_prior : Integrable lik prior :=
    Integrable.of_bound hlik_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (hlik_pos z)]; exact hlik_le z)
  have hpx_le1 : px ≤ 1 := by
    calc px = ∫ z, lik z ∂prior := rfl
      _ ≤ ∫ _z, (1 : ℝ) ∂prior :=
          integral_mono hlik_int_prior (integrable_const 1) hlik_le
      _ = 1 := by simp
  by_cases hkl : q ≪ prior ∧ Integrable (llr q prior) q
  · by_cases hrecon_top : (∫⁻ z, ENNReal.ofReal (-Real.log (lik z)) ∂q) = ⊤
    · rw [hrecon_top, top_add]; exact le_top
    · have hrec_nn : ∀ z, 0 ≤ -Real.log (lik z) :=
        fun z => neg_nonneg.mpr (Real.log_nonpos (hlik_pos z).le (hlik_le z))
      have hrec_int : Integrable (fun z => -Real.log (lik z)) q := by
        refine ⟨(hlik_meas.log.neg).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hrec_nn)]
        exact lt_top_iff_ne_top.mpr hrecon_top
      have hrec_eq : ∫⁻ z, ENNReal.ofReal (-Real.log (lik z)) ∂q =
          ENNReal.ofReal (∫ z, -Real.log (lik z) ∂q) :=
        (ofReal_integral_eq_lintegral_ofReal hrec_int (Filter.Eventually.of_forall hrec_nn)).symm
      have hrec_int_nn : 0 ≤ ∫ z, -Real.log (lik z) ∂q := integral_nonneg hrec_nn
      have hkl_eq : InformationTheory.klDiv q prior = ENNReal.ofReal (∫ z, llr q prior z ∂q) := by
        rw [InformationTheory.klDiv_of_ac_of_integrable hkl.1 hkl.2]
        simp
      have hkl_nn : 0 ≤ ∫ z, llr q prior z ∂q := by
        have := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hkl.1 hkl.2
        simpa using this
      -- Bound `∫ (lik z / px) * (prior.rnDeriv q z).toReal ∂q ≤ 1` via `withDensity_rnDeriv_le`.
      have hrhs_meas : Measurable (fun z => (lik z / px) * (prior.rnDeriv q z).toReal) :=
        (hlik_meas.div_const px).mul (Measure.measurable_rnDeriv prior q).ennreal_toReal
      have hrhs_nn : ∀ z, 0 ≤ (lik z / px) * (prior.rnDeriv q z).toReal :=
        fun z => mul_nonneg (div_nonneg (hlik_pos z).le hpx_pos.le) ENNReal.toReal_nonneg
      have hrhs_int : Integrable (fun z => (lik z / px) * (prior.rnDeriv q z).toReal) q := by
        refine Integrable.mono' ((Measure.integrable_toReal_rnDeriv (μ := prior) (ν := q)).const_mul (1 / px))
          hrhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hrhs_nn z)]
        have hdiv : lik z / px ≤ 1 / px := div_le_div_of_nonneg_right (hlik_le z) hpx_pos.le
        exact mul_le_mul_of_nonneg_right hdiv ENNReal.toReal_nonneg
      have hrhs_le_one : ∫ z, (lik z / px) * (prior.rnDeriv q z).toReal ∂q ≤ 1 := by
        have hl : ∫⁻ z, ENNReal.ofReal ((lik z / px) * (prior.rnDeriv q z).toReal) ∂q ≤ 1 := by
          have hae : (fun z => ENNReal.ofReal ((lik z / px) * (prior.rnDeriv q z).toReal)) =ᵐ[q]
              fun z => ENNReal.ofReal (lik z / px) * prior.rnDeriv q z := by
            filter_upwards [Measure.rnDeriv_lt_top prior q] with z hz
            rw [ENNReal.ofReal_mul (div_nonneg (hlik_pos z).le hpx_pos.le),
              ENNReal.ofReal_toReal hz.ne]
          calc ∫⁻ z, ENNReal.ofReal ((lik z / px) * (prior.rnDeriv q z).toReal) ∂q
              = ∫⁻ z, ENNReal.ofReal (lik z / px) * prior.rnDeriv q z ∂q := lintegral_congr_ae hae
            _ = ∫⁻ z, prior.rnDeriv q z * ENNReal.ofReal (lik z / px) ∂q := by
                simp_rw [mul_comm]
            _ = ∫⁻ z, ENNReal.ofReal (lik z / px) ∂(q.withDensity (prior.rnDeriv q)) :=
                (lintegral_withDensity_eq_lintegral_mul q (Measure.measurable_rnDeriv prior q)
                  ((hlik_meas.div_const px).ennreal_ofReal)).symm
            _ ≤ ∫⁻ z, ENNReal.ofReal (lik z / px) ∂prior :=
                lintegral_mono' (Measure.withDensity_rnDeriv_le prior q) le_rfl
            _ = ENNReal.ofReal (∫ z, lik z / px ∂prior) :=
                (ofReal_integral_eq_lintegral_ofReal (hlik_int_prior.div_const px)
                  (Filter.Eventually.of_forall fun z => div_nonneg (hlik_pos z).le hpx_pos.le)).symm
            _ = 1 := by
                rw [integral_div, div_self hpx_pos.ne', ENNReal.ofReal_one]
        have hle_ofReal : ENNReal.ofReal (∫ z, (lik z / px) * (prior.rnDeriv q z).toReal ∂q) ≤
            ENNReal.ofReal 1 := by
          rw [ofReal_integral_eq_lintegral_ofReal hrhs_int (Filter.Eventually.of_forall hrhs_nn),
            ENNReal.ofReal_one]
          exact hl
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_ofReal
      -- Apply `x + 1 ≤ exp x` pointwise and integrate against `q`.
      have hpt : (fun z => Real.log (lik z) - Real.log px - llr q prior z + 1) ≤ᵐ[q]
          fun z => (lik z / px) * (prior.rnDeriv q z).toReal := by
        filter_upwards [exp_neg_llr hkl.1] with z hexp
        have hstep := Real.add_one_le_exp (Real.log (lik z) - Real.log px - llr q prior z)
        have hrew : Real.exp (Real.log (lik z) - Real.log px - llr q prior z) =
            (lik z / px) * (prior.rnDeriv q z).toReal := by
          rw [sub_eq_add_neg (Real.log (lik z) - Real.log px), Real.exp_add, Real.exp_sub,
            Real.exp_log (hlik_pos z), Real.exp_log hpx_pos, hexp]
        rwa [hrew] at hstep
      have hlhs_int : Integrable (fun z => Real.log (lik z) - Real.log px - llr q prior z + 1) q :=
        (((hrec_int.neg.congr (Filter.Eventually.of_forall fun z => neg_neg _)).sub
          (integrable_const (Real.log px))).sub hkl.2).add (integrable_const 1)
      have hint_ineq := integral_mono_ae hlhs_int hrhs_int hpt
      have hlog_int : Integrable (fun z => Real.log (lik z)) q :=
        hrec_int.neg.congr (Filter.Eventually.of_forall fun z => neg_neg _)
      have hsub1 : Integrable (fun z => Real.log (lik z) - Real.log px) q :=
        hlog_int.sub (integrable_const (Real.log px))
      have hsub2 : Integrable (fun z => Real.log (lik z) - Real.log px - llr q prior z) q :=
        hsub1.sub hkl.2
      have hlhs_eval :
          ∫ z, (Real.log (lik z) - Real.log px - llr q prior z + 1) ∂q =
            -(∫ z, -Real.log (lik z) ∂q) - Real.log px - (∫ z, llr q prior z ∂q) + 1 := by
        rw [integral_add hsub2 (integrable_const (1 : ℝ)),
          integral_sub hsub1 hkl.2,
          integral_sub hlog_int (integrable_const (Real.log px)),
          integral_const, integral_const]
        have hneg : ∫ z, Real.log (lik z) ∂q = -(∫ z, -Real.log (lik z) ∂q) := by
          rw [integral_neg, neg_neg]
        rw [hneg]
        simp
      rw [hlhs_eval] at hint_ineq
      have hbound : -Real.log px ≤ (∫ z, -Real.log (lik z) ∂q) + ∫ z, llr q prior z ∂q := by
        linarith
      rw [hrec_eq, hkl_eq, ← ENNReal.ofReal_add hrec_int_nn hkl_nn]
      exact ENNReal.ofReal_le_ofReal hbound
  · have htop : InformationTheory.klDiv q prior = ⊤ := by
      rw [InformationTheory.klDiv_def, ite_eq_right hkl]
    rw [htop, add_top]; exact le_top

/-- **Expected Variational NLL Upper Bound on `ObjectiveExpr.variationalELBO`**:
For `β ≥ 1`, expected negative log marginal likelihood under `ρ` is bounded above by
`(ObjectiveExpr.variationalELBO ρ prior recon enc beta).eval (θ, φ)`. -/
theorem variationalELBO_ge_expected_nll {X Z Θ₁ Θ₂ : Type}
    [MeasurableSpace X] [MeasurableSpace Z]
    (ρ : Measure X) (prior : Measure Z) [IsProbabilityMeasure prior]
    (lik : Θ₁ → X → Z → ℝ) (enc : Θ₂ → Kernel X Z)
    (beta : ℝ≥0) (hβ : 1 ≤ beta) (θ : Θ₁) (φ : Θ₂)
    [IsMarkovKernel (enc φ)]
    (hlik_meas : ∀ x, Measurable (lik θ x))
    (hlik_pos : ∀ x z, 0 < lik θ x z)
    (hlik_le : ∀ x z, lik θ x z ≤ 1)
    (hpx_pos : ∀ x, 0 < ∫ z, lik θ x z ∂prior) :
    ((∫⁻ x, ENNReal.ofReal (-Real.log (∫ z, lik θ x z ∂prior)) ∂ρ : ℝ≥0∞) : EReal) ≤
      (ObjectiveExpr.variationalELBO ρ prior
        (fun θ' x z => ENNReal.ofReal (-Real.log (lik θ' x z))) enc beta).eval (θ, φ) := by
  have hbeta1 :
      (ObjectiveExpr.variationalELBO ρ prior
        (fun θ' x z => ENNReal.ofReal (-Real.log (lik θ' x z))) enc 1).eval (θ, φ) ≤
      (ObjectiveExpr.variationalELBO ρ prior
        (fun θ' x z => ENNReal.ofReal (-Real.log (lik θ' x z))) enc beta).eval (θ, φ) :=
    variationalELBO_mono_beta ρ prior _ enc hβ (θ, φ)
  refine le_trans ?_ hbeta1
  simp only [eval, EReal.coe_ennreal_le_coe_ennreal_iff, ENNReal.coe_one, one_mul]
  exact lintegral_mono fun x =>
    variationalELBO_ge_nll_pointwise prior (enc φ x) (lik θ x)
      (hlik_meas x) (hlik_pos x) (hlik_le x) (hpx_pos x)

/-- **Weak minimax duality for `ObjectiveExpr.saddle`**:
`sup_{θ₂ ∈ D₂} inf_{θ₁ ∈ D₁} payoff θ₁ θ₂ ≤ inf_{θ₁ ∈ D₁} (saddle.eval θ₁)` unconditionally
in `EReal`. -/
theorem saddle_weak_duality {Θ₁ Θ₂ : Type} (D₁ : Set Θ₁) (D₂ : Set Θ₂)
    (payoff : Θ₁ → Θ₂ → EReal) :
    (⨆ θ₂ ∈ D₂, ⨅ θ₁ ∈ D₁, payoff θ₁ θ₂) ≤
      ⨅ θ₁ ∈ D₁, (ObjectiveExpr.saddle D₁ D₂ payoff).eval θ₁ := by
  refine iSup₂_le fun θ₂ hθ₂ => le_iInf₂ fun θ₁ hθ₁ => ?_
  calc (⨅ θ₁' ∈ D₁, payoff θ₁' θ₂) ≤ payoff θ₁ θ₂ := iInf₂_le θ₁ hθ₁
    _ ≤ ⨆ θ₂' ∈ D₂, payoff θ₁ θ₂' := le_iSup₂ (f := fun a _ => payoff θ₁ a) θ₂ hθ₂

/-- Worst-group DRO dominates every individual group objective. -/
theorem worstGroup_ge_group {G Θ : Type} (groups : G → ObjectiveExpr Θ) (g : G) (θ : Θ) :
    (groups g).eval θ ≤ (ObjectiveExpr.worstGroup groups).eval θ :=
  le_iSup (fun g' => (groups g').eval θ) g

/-- Worst-group DRO on a single `Unit` group reduces identically to the inner objective. -/
theorem worstGroup_unit_eq {Θ : Type} (e : ObjectiveExpr Θ) (θ : Θ) :
    (ObjectiveExpr.worstGroup (fun _ : Unit => e)).eval θ = e.eval θ := by
  simp [eval]

/-- Adding regularization with weight `λ = 0` leaves the objective unchanged. -/
theorem addReg_zero {Θ : Type} (base : ObjectiveExpr Θ) (reg : RegAtom Θ) (θ : Θ) :
    (ObjectiveExpr.addReg base reg 0).eval θ = base.eval θ := by
  simp [eval]

/-- Adding nonnegative regularization unconditionally increases objective value in `EReal`. -/
theorem addReg_ge_base {Θ : Type} (base : ObjectiveExpr Θ) (reg : RegAtom Θ) (lam : ℝ≥0) (θ : Θ) :
    base.eval θ ≤ (ObjectiveExpr.addReg base reg lam).eval θ := by
  simp only [eval]
  exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)

/-- Regularized objective is monotone in the penalty weight `λ₁ ≤ λ₂`. -/
theorem addReg_mono_lam {Θ : Type} (base : ObjectiveExpr Θ) (reg : RegAtom Θ)
    {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) (θ : Θ) :
    (ObjectiveExpr.addReg base reg lam₁).eval θ ≤ (ObjectiveExpr.addReg base reg lam₂).eval θ := by
  simp only [eval]
  refine add_le_add le_rfl ?_
  rw [EReal.coe_ennreal_le_coe_ennreal_iff]
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr hlam) _

/-- Adding regularization sets `isRegularized = true` and strictly increments `depth`. -/
theorem addReg_structural_properties {Θ : Type} (base : ObjectiveExpr Θ) (reg : RegAtom Θ)
    (lam : ℝ≥0) :
    (ObjectiveExpr.addReg base reg lam).isRegularized = true ∧
      (ObjectiveExpr.addReg base reg lam).depth = base.depth + 1 :=
  ⟨rfl, rfl⟩

/-- `worstGroup` and `saddle` objectives satisfy `isMinimax = true`, preserved under `addReg`. -/
theorem minimax_combinators_isMinimax {G Θ Θ₁ Θ₂ : Type}
    (groups : G → ObjectiveExpr Θ) (D₁ : Set Θ₁) (D₂ : Set Θ₂)
    (payoff : Θ₁ → Θ₂ → EReal) (reg : RegAtom Θ) (lam : ℝ≥0) :
    (ObjectiveExpr.worstGroup groups).isMinimax = true ∧
      (ObjectiveExpr.saddle D₁ D₂ payoff).isMinimax = true ∧
      (ObjectiveExpr.addReg (ObjectiveExpr.worstGroup groups) reg lam).isMinimax = true :=
  ⟨rfl, rfl, rfl⟩

/-- `variationalELBO` and `scoreMatch` satisfy `isVariational = true`, preserved under `addReg`. -/
theorem variational_combinators_isVariational {X Z E Θ Θ₁ Θ₂ : Type}
    [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (ρ : Measure X) (prior : Measure Z) (recon : Θ₁ → X → Z → ℝ≥0∞)
    (enc : Θ₂ → Kernel X Z) (beta : ℝ≥0)
    (noisedLaw : ℝ → Measure E) (timeWeight : Measure ℝ)
    (scoreNet : Θ → ℝ → E → E) (trueScore : ℝ → E → E)
    (reg : RegAtom Θ) (lam : ℝ≥0) :
    (ObjectiveExpr.variationalELBO ρ prior recon enc beta).isVariational = true ∧
      (ObjectiveExpr.scoreMatch noisedLaw timeWeight scoreNet trueScore).isVariational = true ∧
      (ObjectiveExpr.addReg (ObjectiveExpr.scoreMatch noisedLaw timeWeight scoreNet trueScore)
        reg lam).isVariational = true :=
  ⟨rfl, rfl, rfl⟩

/-! ### Decoupled Training vs. Deployment Evaluation Objective (`Δ_eval`) -/

/-- Decoupled training vs. deployment objective separating the optimization surrogate
`trainObjective` (e.g. regularized cross-entropy or margin loss) from the nonnegative deployment
evaluation loss `evalLoss` (e.g. 0-1 classification error). -/
structure DecoupledObjective (O Y Θ : Type) where
  trainObjective : ObjectiveExpr Θ
  evalLoss : LossAtom O Y
  evalLoss_nonneg : evalLoss.isNonneg = true

namespace DecoupledObjective

/-- Population evaluation risk `∫⁻ z, evalLoss(model θ z.1, z.2) dρ` in `ℝ≥0∞`. -/
def evalRisk {X Y O Θ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (d : DecoupledObjective O Y Θ) (ρ : Measure (X × Y)) (model : Θ → X → O) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, d.evalLoss.evalENN (model θ z.1) z.2 ∂ρ

/-- Exact agreement between `DecoupledObjective.evalRisk` and `ObjectiveExpr.expected` evaluated
on `d.evalLoss`. -/
theorem evalRisk_coe_eq_expected {X Y O Θ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (d : DecoupledObjective O Y Θ) (ρ : Measure (X × Y)) (model : Θ → X → O) (θ : Θ) :
    ((d.evalRisk ρ model θ : ℝ≥0∞) : EReal) =
      (ObjectiveExpr.expected ρ model d.evalLoss).eval θ := by
  simp [evalRisk, ObjectiveExpr.eval, expectedLossEval, d.evalLoss_nonneg]

/-- Evaluation risk under a `[0, 1]`-bounded evaluation loss and probability measure is at most `1`. -/
theorem evalRisk_le_one_of_isBounded01 {X Y O Θ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (d : DecoupledObjective O Y Θ) (hb : d.evalLoss.isBounded01 = true)
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] (model : Θ → X → O) (θ : Θ) :
    d.evalRisk ρ model θ ≤ 1 := by
  calc d.evalRisk ρ model θ
      ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂ρ :=
          lintegral_mono fun z => LossAtom.evalENN_le_one_of_isBounded01 d.evalLoss hb _ _
    _ = 1 := by simp

/-- **Surrogate calibration / dominance transfer**: if a nonnegative training loss `trainLoss`
pointwise dominates `evalLoss` up to factor `c : ℝ≥0∞` (`c ≠ ⊤`), then `evalRisk` is bounded by
`c` times the expected training loss. -/
theorem evalRisk_le_surrogate_mul {X Y O Θ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (d : DecoupledObjective O Y Θ) (ρ : Measure (X × Y)) (model : Θ → X → O)
    (trainLoss : LossAtom O Y) (htrain_nn : trainLoss.isNonneg = true)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (θ : Θ)
    (hdom : ∀ z : X × Y, d.evalLoss.evalENN (model θ z.1) z.2 ≤
      c * trainLoss.evalENN (model θ z.1) z.2) :
    ((d.evalRisk ρ model θ : ℝ≥0∞) : EReal) ≤
      ((c : ℝ≥0∞) : EReal) * (ObjectiveExpr.expected ρ model trainLoss).eval θ := by
  simp only [evalRisk, ObjectiveExpr.eval, expectedLossEval, htrain_nn, ↓reduceIte,
    ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff]
  calc ∫⁻ z, d.evalLoss.evalENN (model θ z.1) z.2 ∂ρ
      ≤ ∫⁻ z, c * trainLoss.evalENN (model θ z.1) z.2 ∂ρ := lintegral_mono hdom
    _ = c * ∫⁻ z, trainLoss.evalENN (model θ z.1) z.2 ∂ρ := lintegral_const_mul' c _ hc

end DecoupledObjective

end ObjectiveExpr

end OpenTheory.Objects.Objective
