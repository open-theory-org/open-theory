import Foundations.ODE.Uniqueness
import Foundations.ODE.LogisticPlateau
import Objects.Setup
import Objects.Optimizer.Algorithm
import Assumptions.Lattice
import Assumptions.Learner.Optimizer
import Problems.Taxonomy
import Problems.Guarantees
import Problems.Dominance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic

/-!
# Mode Decoupling: Gradient Flow of a Two-Layer Linear Network (`Theorems/Optimization/PlateauFlow.lean`)

Layer 5 (`Theorems.Optimization.PlateauFlow`) proves exact mode decoupling and uniform plateau
convergence on `Objects.LogInvWindow` for continuous-time gradient flow on `½‖B A - C‖²_F`,
grounded directly onto Layer 1–4 abstractions:
- `Foundations.ODE.unique_of_contDiff` (autonomous `C¹` ODE uniqueness);
- `Foundations.ODE.LogisticPlateau.{logisticMode, denom_ge_one, logisticMode_zero,
  hasDerivAt_logisticMode, plateau}` (exact scalar logistic dynamics);
- `Objects.Optimizer.FlowAlgorithm` & `Objects.FlowSetup`;
- `Objects.LogInvWindow` (`[c₁ log(1/ε), c₂ log(1/ε)]`, `S2-GAP-1`);
- `Assumptions.Learner.Optimizer.{IsContinuousTime, LayerBalanced}`;
- `Problems.TheoremFamily`.

Main exports:
- `diagFlowAlgorithm` / `diagFlowSetup`: canonical continuous-time `FlowAlgorithm` & `FlowSetup`
  for diagonal two-layer linear gradient flow;
- `initState_layerBalanced`: certifies `LayerBalanced` for aligned initialization `ε I` (`H ≤ M, N`);
- `flow_exists`, `flow_decouples`, `flow_plateau`: mode decoupling and plateau window convergence;
- `gradField_rotate`, `rotate_solves`, `prodBA_rotate`: orthogonal invariance of gradient flow;
- `alignedDiagPlateau_theoremFamily`: `Problems.TheoremFamily` on the shared diagonal-plateau
  carrier `(σ, c₁, c₂, p₀, δ)` (dominated by `BalancedPlateau.balancedDiagPlateau_theoremFamily`).
-/

noncomputable section
open Set Real Filter Topology Matrix MeasureTheory
open OpenTheory.Foundations.ODE OpenTheory.Foundations.ODE.LogisticPlateau
open OpenTheory.Objects OpenTheory.Objects.Optimizer
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.Learner.Optimizer
open OpenTheory.Problems
open scoped NNReal

namespace OpenTheory.Theorems.Optimization.PlateauFlow

/-! ### The two-layer linear network gradient flow -/

variable {M N H : ℕ}

/-- The two-layer linear network parameter state `(A, B)` with `A : H × M` and `B : N × H`. -/
abbrev State (M N H : ℕ) := (Fin H → Fin M → ℝ) × (Fin N → Fin H → ℝ)

/-- The network product `(B A) i j`. -/
def prodBA (p : State M N H) (i : Fin N) (j : Fin M) : ℝ := ∑ l, p.2 i l * p.1 l j

/-- Gradient-flow vector field of `½‖B A - C‖²_F`: `Ȧ = Bᵀ (C - B A)`, `Ḃ = (C - B A) Aᵀ`. -/
def gradField (C : Matrix (Fin N) (Fin M) ℝ) (p : State M N H) : State M N H :=
  (fun k j => ∑ i, p.2 i k * (C i j - prodBA p i j),
   fun i k => ∑ j, (C i j - prodBA p i j) * p.1 k j)

/-- The same vector field in matrix notation. -/
theorem gradField_eq_matrix (C : Matrix (Fin N) (Fin M) ℝ) (p : State M N H) :
    gradField C p =
      (Matrix.transpose (Matrix.of p.2) * (C - Matrix.of p.2 * Matrix.of p.1),
        (C - Matrix.of p.2 * Matrix.of p.1) * Matrix.transpose (Matrix.of p.1)) := by
  ext k j <;> simp [gradField, prodBA, Matrix.mul_apply]

theorem gradField_contDiff (C : Matrix (Fin N) (Fin M) ℝ) :
    ContDiff ℝ 1 (gradField (H := H) C) := by
  refine ContDiff.prodMk ?_ ?_ <;>
  · refine contDiff_pi.2 fun k => contDiff_pi.2 fun j => ?_
    simp only [prodBA]
    fun_prop

/-! ### The explicit diagonal solution -/

/-- Diagonal data: `C i j = σ i` if `i = j`, else `0`. -/
def diagData (σ : ℕ → ℝ) : Matrix (Fin N) (Fin M) ℝ := fun i j => if (i : ℕ) = j then σ i else 0

/-- Amplitude of mode `k`: `√(logisticMode (σ k) ε t)`, the common value of `a_k = b_k`. -/
def amp (σ : ℕ → ℝ) (ε t : ℝ) (k : ℕ) : ℝ := √(logisticMode (σ k) ε t)

/-- The diagonal candidate trajectory: `A k j = δ_{kj} a_k`, `B i k = δ_{ik} a_k`. -/
def diagSol (σ : ℕ → ℝ) (ε : ℝ) (t : ℝ) : State M N H :=
  (fun k j => if (k : ℕ) = j then amp σ ε t k else 0,
   fun i k => if (i : ℕ) = k then amp σ ε t k else 0)

variable {σ : ℕ → ℝ} {ε : ℝ}

theorem logisticMode_pos {σ' : ℝ} (hε : 0 < ε) (h : ε ^ 2 < σ') (t : ℝ) :
    0 < logisticMode σ' ε t := by
  have hσ : 0 < σ' := lt_of_le_of_lt (by positivity) h
  exact div_pos hσ (lt_of_lt_of_le one_pos (denom_ge_one hε h t))

theorem amp_sq (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i) (t : ℝ) (k : ℕ) :
    amp σ ε t k * amp σ ε t k = logisticMode (σ k) ε t :=
  mul_self_sqrt (logisticMode_pos hε (hσ k) t).le

/-- `ȧ = a (σ - a²)`. -/
theorem hasDerivAt_amp (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i) (t : ℝ) (k : ℕ) :
    HasDerivAt (fun t => amp σ ε t k)
      (amp σ ε t k * (σ k - amp σ ε t k * amp σ ε t k)) t := by
  have hpos := logisticMode_pos hε (hσ k) t
  have := (hasDerivAt_logisticMode hε (hσ k) t).sqrt hpos.ne'
  show HasDerivAt (fun y => √(logisticMode (σ k) ε y)) _ t
  convert this using 1
  rw [amp_sq hε hσ, amp]
  have hs : 0 < √(logisticMode (σ k) ε t) := sqrt_pos.2 hpos
  field_simp
  rw [sq_sqrt hpos.le]

/-- The network product `B A` of the diagonal candidate trajectory. -/
theorem diagSol_prod (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i) (t : ℝ)
    (i : Fin N) (j : Fin M) :
    prodBA (diagSol (M := M) (N := N) (H := H) σ ε t) i j =
      if (i : ℕ) = j ∧ (i : ℕ) < H then logisticMode (σ i) ε t else 0 := by
  simp only [prodBA, diagSol]
  by_cases hiH : (i : ℕ) < H
  · rw [Finset.sum_eq_single ⟨i, hiH⟩]
    · by_cases hij : (i : ℕ) = j
      · have hjH : (j : ℕ) < H := hij ▸ hiH
        simp only [hij, hjH, true_and, ↓reduceIte]
        exact amp_sq hε hσ t j
      · simp only [hij, false_and, ↓reduceIte, mul_zero]
    · intro l _ hl
      have : (i : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp only [this, ↓reduceIte, zero_mul]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hiH]
    · intro l _
      have : (i : ℕ) ≠ l := fun h => hiH (h ▸ l.isLt)
      simp [this]

/-- The aligned, balanced initialization `A(0) = ε I`, `B(0) = ε I`. -/
def initState (ε : ℝ) : State M N H :=
  (fun k j => if (k : ℕ) = j then ε else 0, fun i k => if (i : ℕ) = k then ε else 0)

theorem smul_initState_one (ε : ℝ) :
    ε • (initState (M := M) (N := N) (H := H) 1) = initState ε := by
  ext k j <;> simp [initState]

/-- The aligned initialization `initState ε` satisfies Layer 3
`Assumptions.Learner.Optimizer.LayerBalanced` whenever `H ≤ M` and `H ≤ N`. -/
theorem initState_layerBalanced (hHM : H ≤ M) (hHN : H ≤ N) (ε : ℝ) :
    LayerBalanced (Matrix.of (initState (M := M) (N := N) (H := H) ε).1)
      (Matrix.of (initState (M := M) (N := N) (H := H) ε).2) := by
  unfold LayerBalanced initState
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hkM : (k : ℕ) < M := lt_of_lt_of_le k.2 hHM
  have hkN : (k : ℕ) < N := lt_of_lt_of_le k.2 hHN
  rw [Finset.sum_eq_single ⟨k, hkM⟩, Finset.sum_eq_single ⟨k, hkN⟩]
  · by_cases hkl : k = l
    · subst hkl; simp
    · have hne : (l : ℕ) ≠ k := fun h => hkl (Fin.ext h.symm)
      simp [hne, Ne.symm hne]
  · intro i _ hi
    have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    simp [hne]
  · simp
  · intro j _ hj
    have hne : (k : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · simp

theorem amp_zero (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i) (k : ℕ) : amp σ ε 0 k = ε := by
  have hσk : σ k ≠ 0 := (lt_of_le_of_lt (by positivity) (hσ k)).ne'
  rw [amp, logisticMode_zero hε.ne' hσk, sqrt_sq hε.le]

theorem diagSol_zero (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i) :
    diagSol (M := M) (N := N) (H := H) σ ε 0 = initState ε := by
  simp only [diagSol, initState, amp_zero hε hσ]

theorem diagSol_fst (t : ℝ) (k : Fin H) (j : Fin M) :
    (diagSol (M := M) (N := N) (H := H) σ ε t).1 k j = if (k : ℕ) = j then amp σ ε t k else 0 :=
  rfl

theorem diagSol_snd (t : ℝ) (i : Fin N) (k : Fin H) :
    (diagSol (M := M) (N := N) (H := H) σ ε t).2 i k = if (i : ℕ) = k then amp σ ε t k else 0 :=
  rfl

/-- **The diagonal candidate solves the gradient flow.** -/
theorem diagSol_solves (hHM : H ≤ M) (hHN : H ≤ N) (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i)
    (t : ℝ) :
    HasDerivAt (diagSol (M := M) (N := N) (H := H) σ ε)
      (gradField (diagData σ) (diagSol σ ε t)) t := by
  have hd := hasDerivAt_amp hε hσ t
  refine HasDerivAt.prodMk ?_ ?_
  · refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun j => ?_
    have hkN : (k : ℕ) < N := lt_of_lt_of_le k.isLt hHN
    simp only [diagSol_snd]
    rw [Finset.sum_eq_single ⟨k, hkN⟩]
    · rw [diagSol_prod hε hσ]
      by_cases hkj : (k : ℕ) = j
      · have hc : ((⟨k, hkN⟩ : Fin N) : ℕ) = j ∧ ((⟨k, hkN⟩ : Fin N) : ℕ) < H := ⟨hkj, k.isLt⟩
        have hC : diagData σ ⟨k, hkN⟩ j = σ k := by simp [diagData, hkj]
        have hfun : (fun x => if (k : ℕ) = j then amp σ ε x k else 0) = fun x => amp σ ε x k := by
          funext x; simp [hkj]
        simp only [hc, hC, hfun, ↓reduceIte]
        rw [ite_eq_left (show (k : ℕ) = j ∧ True from ⟨hkj, trivial⟩), ← amp_sq hε hσ t k]
        exact hd k
      · have hC : diagData σ ⟨k, hkN⟩ j = 0 := by simp [diagData, hkj]
        simp only [hC, hkj, ↓reduceIte]
        convert hasDerivAt_const t (0 : ℝ) using 1
        simp
    · intro i _ hi
      have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  · refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
    have hkM : (k : ℕ) < M := lt_of_lt_of_le k.isLt hHM
    simp only [diagSol_fst]
    rw [Finset.sum_eq_single ⟨k, hkM⟩]
    · rw [diagSol_prod hε hσ]
      by_cases hik : (i : ℕ) = k
      · have hc : (i : ℕ) = ((⟨k, hkM⟩ : Fin M) : ℕ) ∧ (i : ℕ) < H := ⟨hik, hik ▸ k.isLt⟩
        have hC : diagData σ i ⟨k, hkM⟩ = σ k := by simp [diagData, hik]
        simp only [hc, hC, ↓reduceIte]
        convert hd k using 1
        simp only [true_and, k.isLt, ↓reduceIte]
        rw [← amp_sq hε hσ t k]
        ring
      · have hC : diagData σ i ⟨k, hkM⟩ = 0 := by simp [diagData, hik]
        simp only [hC, hik, ↓reduceIte]
        convert hasDerivAt_const t (0 : ℝ) using 1
        simp
    · intro j _ hj
      have : (k : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

/-! ### Canonical `Objects.Optimizer.FlowAlgorithm` and `Objects.FlowSetup` Grounding -/

/-- Canonical Layer 2 `Objects.Optimizer.FlowAlgorithm` realizing the diagonal gradient-flow
trajectory from `initState ε` (with `traj _ 0 u = u` enforced identically at `t = 0`). -/
def diagFlowAlgorithm (σ : ℕ → ℝ) (ε : ℝ) :
    FlowAlgorithm (Fin 1 → (Fin M → ℝ) × (Fin N → ℝ)) (State M N H) (State M N H) where
  init := Measure.dirac (initState ε)
  traj := fun _ t u => if t = 0 then u else diagSol σ ε (t : ℝ)
  traj_zero := fun _ _ => ite_eq_left rfl
  params := id

/-- Canonical Layer 2 `Objects.FlowSetup` packaging the two-layer linear network `x ↦ B A x`
under squared error loss and `diagFlowAlgorithm`. -/
def diagFlowSetup (σ : ℕ → ℝ) (ε : ℝ) (P : Measure (Fin M → ℝ))
    (κ : ProbabilityTheory.Kernel (Fin M → ℝ) (Fin N → ℝ))
    (S : Measure (Fin 1 → (Fin M → ℝ) × (Fin N → ℝ))) :
    FlowSetup (Fin M → ℝ) (Fin N → ℝ) (Fin N → ℝ) (State M N H) (State M N H) 1 where
  world := { population := P, task := κ }
  sampling := S
  model := fun p x i => ∑ j, prodBA p i j * x j
  algorithm := (diagFlowAlgorithm σ ε).toAlgorithm
  loss := fun y_hat y => (((1 / 2 : ℝ) * ∑ i, (y_hat i - y i) ^ 2 : ℝ) : EReal)

theorem diagFlowAlgorithm_isContinuousTime (σ : ℕ → ℝ) (ε : ℝ) :
    IsContinuousTime (diagFlowAlgorithm (M := M) (N := N) (H := H) σ ε).toAlgorithm :=
  IsContinuousTime.of_flow _

theorem diagFlowAlgorithm_traj_eq_diagSol (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i)
    (d : Fin 1 → (Fin M → ℝ) × (Fin N → ℝ)) (t : ℝ≥0) :
    (diagFlowAlgorithm (M := M) (N := N) (H := H) σ ε).traj d t (initState ε) =
      diagSol σ ε (t : ℝ) := by
  simp only [diagFlowAlgorithm]
  split_ifs with ht
  · subst ht
    exact (diagSol_zero hε hσ).symm
  · rfl

/-- The diagonal `FlowAlgorithm` trajectory started from `initState ε` solves the exact gradient
flow ODE for all `t ≥ 0`, witnessing non-vacuity of `flow_decouples`. -/
theorem diagFlowAlgorithm_solves (hHM : H ≤ M) (hHN : H ≤ N) (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i)
    (d : Fin 1 → (Fin M → ℝ) × (Fin N → ℝ)) :
    (diagFlowAlgorithm (M := M) (N := N) (H := H) σ ε).traj d 0 (initState ε) = initState ε ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt
          (fun s : ℝ =>
            (diagFlowAlgorithm (M := M) (N := N) (H := H) σ ε).traj d s.toNNReal (initState ε))
          (gradField (diagData σ)
            ((diagFlowAlgorithm (M := M) (N := N) (H := H) σ ε).traj d t.toNNReal (initState ε)))
          (Ici t) t := by
  refine ⟨(diagFlowAlgorithm (M := M) (N := N) (H := H) σ ε).traj_zero d (initState ε),
    fun t ht => ?_⟩
  rw [diagFlowAlgorithm_traj_eq_diagSol hε hσ d t.toNNReal, Real.coe_toNNReal t ht]
  have hsol := (diagSol_solves (M := M) (N := N) (H := H) hHM hHN hε hσ t).hasDerivWithinAt
    (s := Ici t)
  refine hsol.congr (fun s hs => ?_) ?_
  · have hs0 : 0 ≤ s := ht.trans hs
    rw [diagFlowAlgorithm_traj_eq_diagSol hε hσ d s.toNNReal, Real.coe_toNNReal s hs0]
  · rw [diagFlowAlgorithm_traj_eq_diagSol hε hσ d t.toNNReal, Real.coe_toNNReal t ht]

/-- **Mode decoupling.** Every gradient-flow trajectory from the aligned, balanced initialization
`ε I` on diagonal data has network product
`(B A)(t) i j = if i = j and i < H then logisticMode (σ i) ε t else 0`. -/
theorem flow_decouples (hHM : H ≤ M) (hHN : H ≤ N) (hε : 0 < ε) (hσ : ∀ i, ε ^ 2 < σ i)
    {T : ℝ} {f : ℝ → State M N H} (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (gradField (diagData σ) (f t)) (Ici t) t)
    (h0 : f 0 = initState ε) :
    ∀ t ∈ Icc 0 T, ∀ i j,
      prodBA (f t) i j = if (i : ℕ) = j ∧ (i : ℕ) < H then logisticMode (σ i) ε t else 0 := by
  have hg : ∀ t, HasDerivAt (diagSol (M := M) (N := N) (H := H) σ ε)
      (gradField (diagData σ) (diagSol σ ε t)) t := diagSol_solves hHM hHN hε hσ
  have heq := unique_of_contDiff (gradField_contDiff (diagData σ)) hf hf'
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    (h0.trans (diagSol_zero hε hσ).symm)
  intro t ht i j
  rw [heq ht, diagSol_prod hε hσ]

/-- **The plateau for the network product on `Objects.LogInvWindow`.** On the logarithmic window
`LogInvWindow c₁ c₂ ε = [c₁ log(1/ε), c₂ log(1/ε)]`, every gradient-flow trajectory from `ε I`
that runs past `t` has every entry of `B A` within `δ` of the signal-mode projection. -/
theorem flow_plateau (hHM : H ≤ M) (hHN : H ≤ N) {σmin : ℝ} (hmin : 0 < σmin)
    (hσ : ∀ i, σmin ≤ σ i) {c₁ c₂ : ℝ} (signal : Fin H → Prop) [DecidablePred signal]
    (hsig : ∀ k, signal k → 1 < σ k * c₁) (hnoise : ∀ k, ¬ signal k → σ k * c₂ < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (T : ℝ) (f : ℝ → State M N H), ContinuousOn f (Icc 0 T) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt f (gradField (diagData σ) (f t)) (Ici t) t) →
      f 0 = initState ε →
      ∀ t ∈ LogInvWindow c₁ c₂ ε, 0 ≤ t → t ≤ T → ∀ i j,
        |prodBA (f t) i j -
          (if h : (i : ℕ) = j ∧ (i : ℕ) < H then (if signal ⟨i, h.2⟩ then σ i else 0) else 0)| < δ := by
  have hpl := plateau (σ := fun k : Fin H => σ k) (fun k => lt_of_lt_of_le hmin (hσ k)) signal
    hsig hnoise hδ
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ^ 2 < σmin := by
    have : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
    have h2 := (this.eventually (gt_mem_nhds (by simpa using hmin))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [h2, self_mem_nhdsWithin] with ε h hε using ⟨hε, h⟩
  filter_upwards [hpl, hsmall] with ε hε ⟨hεpos, hεσ⟩ T f hf hf' h0 t ht ht0 htT i j
  have hσ' : ∀ i, ε ^ 2 < σ i := fun i => lt_of_lt_of_le hεσ (hσ i)
  rw [flow_decouples hHM hHN hεpos hσ' hf hf' h0 t ⟨ht0, htT⟩ i j]
  split_ifs with h1 hsg
  · obtain ⟨hs, _⟩ := hε t ht ⟨i, h1.2⟩
    rw [abs_sub_comm]; exact hs hsg
  · obtain ⟨_, hn⟩ := hε t ht ⟨i, h1.2⟩
    rw [sub_zero]; exact hn hsg
  · simpa using hδ

/-! ### Invariance under orthogonal changes of basis -/

/-- Rotating outputs by `Uᵀ` and inputs by `V`: `(A, B) ↦ (A V, Uᵀ B)`. -/
def rotate (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ) (p : State M N H) :
    State M N H :=
  (Matrix.of p.1 * V, Matrix.transpose U * Matrix.of p.2)

theorem of_prodBA (p : State M N H) :
    Matrix.of (prodBA p) = Matrix.of p.2 * Matrix.of p.1 := by
  ext i j; simp [prodBA, Matrix.mul_apply]

theorem prodBA_rotate (U : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin M) (Fin M) ℝ)
    (p : State M N H) : Matrix.of (prodBA (rotate U V p)) = Uᵀ * Matrix.of (prodBA p) * V := by
  rw [of_prodBA, of_prodBA]
  show (Uᵀ * Matrix.of p.2) * (Matrix.of p.1 * V) = _
  simp only [Matrix.mul_assoc]

/-- **Orthogonal invariance of the gradient field.** If `U Uᵀ = I` and `V Vᵀ = I`, then
`gradField (Uᵀ C V) (rotate U V p) = rotate U V (gradField C p)`. -/
theorem gradField_rotate {U : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hU : U * Matrix.transpose U = 1) (hV : V * Matrix.transpose V = 1)
    (C : Matrix (Fin N) (Fin M) ℝ) (p : State M N H) :
    gradField (Matrix.transpose U * C * V) (rotate U V p) = rotate U V (gradField C p) := by
  set A : Matrix (Fin H) (Fin M) ℝ := Matrix.of p.1
  set B : Matrix (Fin N) (Fin H) ℝ := Matrix.of p.2
  have hBA : (Matrix.transpose U * B) * (A * V) = Matrix.transpose U * (B * A) * V := by
    simp only [Matrix.mul_assoc]
  have hr : Matrix.transpose U * C * V - Matrix.transpose U * (B * A) * V =
      Matrix.transpose U * (C - B * A) * V := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [gradField_eq_matrix, gradField_eq_matrix]
  refine Prod.ext ?_ ?_
  · show Matrix.transpose (Matrix.transpose U * B) *
        (Matrix.transpose U * C * V - (Matrix.transpose U * B) * (A * V)) =
      (Matrix.transpose B * (C - B * A)) * V
    rw [hBA, hr, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU, Matrix.one_mul]
  · show (Matrix.transpose U * C * V - (Matrix.transpose U * B) * (A * V)) *
        Matrix.transpose (A * V) = Matrix.transpose U * ((C - B * A) * Matrix.transpose A)
    rw [hBA, hr, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hV, Matrix.one_mul]

/-- **Solutions rotate to solutions.** A gradient-flow trajectory for data `C` is mapped by
`rotate U V` to a trajectory for `Uᵀ C V`. -/
theorem rotate_solves {U : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hU : U * Matrix.transpose U = 1) (hV : V * Matrix.transpose V = 1)
    (C : Matrix (Fin N) (Fin M) ℝ) {f : ℝ → State M N H} {t : ℝ}
    (hf : HasDerivAt f (gradField C (f t)) t) :
    HasDerivAt (fun s => rotate U V (f s))
      (gradField (Matrix.transpose U * C * V) (rotate U V (f t))) t := by
  rw [gradField_rotate hU hV]
  let Llin : State M N H →ₗ[ℝ] State M N H :=
    { toFun := rotate U V
      map_add' := fun p q => by
        simp only [rotate, Prod.fst_add, Prod.snd_add]
        congr 1
        · exact Matrix.add_mul (Matrix.of p.1) (Matrix.of q.1) V
        · exact Matrix.mul_add (Matrix.transpose U) (Matrix.of p.2) (Matrix.of q.2)
      map_smul' := fun c p => by
        simp only [rotate, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        congr 1
        · exact Matrix.smul_mul c (Matrix.of p.1) V
        · exact Matrix.mul_smul (Matrix.transpose U) c (Matrix.of p.2) }
  let L : State M N H →L[ℝ] State M N H := LinearMap.toContinuousLinearMap Llin
  exact L.hasFDerivAt.comp_hasDerivAt t hf

/-! ### First-Class `Problems.TheoremFamily` Export on Shared Diagonal-Plateau Carrier -/

/-- Canonical asymptotic implicit-bias signature for gradient-flow plateau convergence. -/
def plateauFlowSignature : GuaranteeSignature where
  observable := .implicitBias
  operator := .limitEndpoint
  quantifier := .asymptotic
  modality := .exact

/-- Shared diagonal-plateau setup carrier `(σ, c₁, c₂, p₀, δ)` enabling kernel-checked `Dominates`
between `BalancedPlateau` and `PlateauFlow`. -/
abbrev DiagPlateauCarrier (M N H : ℕ) := (ℕ → ℝ) × ℝ × ℝ × State M N H × ℝ

/-- Shared diagonal-plateau conclusion: uniform convergence of `prodBA (f t)` on
`LogInvWindow c₁ c₂ ε` as `ε → 0⁺`. -/
def DiagPlateauConclusion (q : DiagPlateauCarrier M N H) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f : ℝ → State M N H,
    (∀ t, HasDerivAt f (gradField (diagData q.1) (f t)) t) →
    f 0 = ε • q.2.2.2.1 →
    ∀ t ∈ LogInvWindow q.2.1 q.2.2.1 ε, ∀ i j,
      |prodBA (f t) i j - (if (i : ℕ) = j ∧ 1 < q.1 i * q.2.1 then q.1 i else 0)| < q.2.2.2.2

/-- `Problems.TheoremFamily` for aligned diagonal gradient-flow plateau convergence on
`DiagPlateauCarrier M N H`. -/
def alignedDiagPlateau_theoremFamily (M N H : ℕ) :
    TheoremFamily (DiagPlateauCarrier M N H) where
  region := {q |
    H ≤ M ∧ H ≤ N ∧
    q.2.2.2.1 = initState 1 ∧
    0 < q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧
    (∃ σmin : ℝ, 0 < σmin ∧ ∀ k, σmin ≤ q.1 k) ∧
    (∀ k : ℕ, k < M → k < N → 1 < q.1 k * q.2.1 ∨ q.1 k * q.2.2.1 < 1) ∧
    (∀ k : ℕ, H ≤ k → k < M → k < N → ¬ 1 < q.1 k * q.2.1) ∧
    0 < q.2.2.2.2}
  conclusion := DiagPlateauConclusion
  family := .optimization
  signature := plateauFlowSignature
  proved := fun q hq => by
    classical
    rcases q with ⟨σ, c₁, c₂, p₀, δ⟩
    obtain ⟨hHM, hHN, hp₀, hc₁, hc₁₂, ⟨σmin, hmin, hσ⟩, hsplit, htail, hδ⟩ := hq
    simp only at hp₀ hc₁ hc₁₂ hσ hsplit htail hδ
    let signal : Fin H → Prop := fun k => 1 < σ k * c₁
    have hsig : ∀ k : Fin H, signal k → 1 < σ k * c₁ := fun _ h => h
    have hnoise : ∀ k : Fin H, ¬ signal k → σ k * c₂ < 1 := fun k hk =>
      (hsplit k (lt_of_lt_of_le k.2 hHM) (lt_of_lt_of_le k.2 hHN)).resolve_left hk
    have hpl := flow_plateau (M := M) (N := N) (H := H) hHM hHN hmin hσ signal hsig hnoise hδ
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 :=
      Ioo_mem_nhdsGT one_pos
    filter_upwards [hpl, hsmall] with ε hε ⟨hε0, hε1⟩ f hf hf0 t ht i j
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
    have ht0 : 0 ≤ t := le_trans (mul_nonneg hc₁.le hlog) ht.1
    have hf0' : f 0 = initState ε := by
      rw [hf0, hp₀, smul_initState_one]
    have hres := hε t f
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).hasDerivWithinAt) hf0' t ht ht0 le_rfl i j
    have htarg :
        (if h : (i : ℕ) = j ∧ (i : ℕ) < H then (if signal ⟨i, h.2⟩ then σ i else 0) else 0) =
        (if (i : ℕ) = j ∧ 1 < σ i * c₁ then σ i else 0) := by
      by_cases hij : (i : ℕ) = j
      · by_cases hiH : (i : ℕ) < H
        · rw [dite_eq_left ⟨hij, hiH⟩]
          simp only [hij, true_and, signal]
        · have hnot : ¬ 1 < σ i * c₁ := htail i (not_lt.mp hiH) (hij ▸ j.2) i.2
          rw [dite_eq_right (fun h => hiH h.2), ite_eq_right (fun h => hnot h.2)]
      · simp [hij]
    rwa [htarg] at hres

end OpenTheory.Theorems.Optimization.PlateauFlow
