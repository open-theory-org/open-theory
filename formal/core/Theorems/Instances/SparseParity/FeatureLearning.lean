import Foundations.Analysis.BooleanFourier
import Assumptions.Instances.SparseParity
import Assumptions.World.Population
import Assumptions.World.Task
import Assumptions.Learner.Optimizer
import Objects.Setup
import Objects.Optimizer.Algorithm
import Problems.Dominance
import Theorems.Representation.FeatureStep
import Theorems.Limits.CSQAndFixedFeature
import StatLean.StatisticalLearning.FiniteClass.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # End-to-End `S`-Blind Neural Feature Learning on Sparse & Staircase Parity

Layer 5 (`Theorems.Instances.SparseParity.FeatureLearning`) upgrades legacy
`Theory/Generative/SparseParityFeatureLearning.lean` directly onto the canonical Stage 2/3 spine
(`Foundations.Analysis.BooleanFourier`, `Assumptions.Instances.SparseParity`,
`Theorems.Representation.FeatureStep`, `Theorems.Limits.CSQAndFixedFeature`,
`Objects.Optimizer.Algorithm`, `Assumptions.Learner.Optimizer.AlgoEquivariant`,
`Problems.TheoremFamily`, `Problems.Dominates`/`DominatesVia`, and first-class zero-`sorry`
`Problems.OpenClaim`) with zero duplication of Walsh–Fourier analysis, Bessel/subspace projection,
or general `L²` fixed-feature / CSQ lower bounds:

1. **Two-Layer Smooth Network Grounding (`SmoothTwoLayerParams`, `staircaseActFn`)**:
   - Directly reuses `Theorems.Representation.FeatureStep.{twoLayerShapes, packTwoLayer,
     preactivation, twoLayerForward, halfSqLoss, outputResidual, replaceEntry,
     loss_hasDerivAt_entry, firstLayerStep, preactivation_step, abcFirstLr_mupAbsorbed}` and
     `Foundations.Analysis.BooleanFourier.{bitToSign, embedBool, walshChar, unifCube, cubeExpect,
     cubeMSE, walshChar_orthonormal, walshDegProj, additive_model_orth_walsh_ge_two}`.
   - `staircaseActFn z := Real.sin z - Real.cos z` is smooth and `2`-Lipschitz, evaluating exact
     Walsh characters on `{0, π/2}`-supported weight rows (`cos_sin_supportWeights`,
     `staircaseActFn_deriv_supportWeights`, `staircaseActFn_val_supportWeights`).
2. **Exact `HasDerivAt` Gradients, `S`-Blind Training, and Canonical `AlgoEquivariant`**:
   - Proves `empLoss_hasDerivAt_W1` (via `FeatureStep.loss_hasDerivAt_entry`) and
     `empLoss_hasDerivAt_W2` (via `FeatureStep.halfSqLoss_hasDerivAt`), connects single-sample
     feature-learning displacement to `ABCParam.mupAbsorbed` (`probeParams_singleSample_preactivation_shift`),
     and proves exact coordinate-permutation equivariance BOTH pointwise
     (`trainedStaircaseParams_permute_equivariant`) AND as a canonical
     `Assumptions.Learner.Optimizer.AlgoEquivariant` certificate on `Objects.Optimizer.Algorithm`
     (`trainedStaircaseAlgorithm_equivariant`).
3. **Finite-Sample Support Recovery & Generalization (`n = O((B_f²/α_min²) log(kd/δ) + (k B_f²/ε) log(k/δ))`)**:
   - `raw_oneStep_gd_support_separation` & `correlated_parity_linear_correlation` (raw un-thresholded
     1-step GD support separation);
   - `deterministic_staircase_recovery`, `staircase_end_to_end_feature_learning_tail`,
     `staircase_end_to_end_generalization_prob`, and `staircase_sample_complexity_generalization`
     directly via `StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le`.
4. **Deduplicated Matching Lower Bounds & Concrete Separation Witness (`d = 32, k = 3`)**:
   - Additive lower bound on leap-1 staircases (`additive_model_staircase_mse_lower_bound` reusing
     `BooleanFourier.additive_model_orth_walsh_ge_two`);
   - Fixed-feature / lazy-kernel lower bounds (`fixed_feature_parity_{avg,worstCase}_mse_lower_bound`
     delegating directly to `CSQAndFixedFeature.walsh_fixed_feature_*`, plus
     `fixed_feature_staircase_worstCase_mse_lower_bound` via `BooleanFourier.walshDegProj`);
   - CSQ query-complexity lower bound (`csq_query_complexity_lower_bound` delegating directly to
     `CSQAndFixedFeature.walsh_csq_query_complexity_lower_bound`);
   - Concrete 4-part separation witness `witness_d32_k3_feature_learning_vs_lazy_separation`
     (`d = 32, k = 3`, width `3`, `n = 6000` samples vs `M = 2480` fixed features and `Q = 49` CSQ).
5. **Canonical `Problems.TheoremFamily`, Kernel-Checked `DominatesVia`, & First-Class `Problems.OpenClaim`**:
   - `staircase_tail_theoremFamily`, `staircase_sampleComplexity_theoremFamily`, and
     `staircase_fixedFeature_theoremFamily`, with kernel-checked `Problems.DominatesVia` from
     `CSQAndFixedFeature.orthonormal_fixed_feature_family` to `staircase_fixedFeature_theoremFamily`
     via orthogonal degree-`k` Walsh projection (`orthonormal_fixedFeature_dominatesVia_staircase`)
     and from `staircase_tail_theoremFamily` to `staircase_sampleComplexity_theoremFamily`;
   - First-class zero-`sorry` `Problems.OpenClaim` (`openClaim_unrestrictedRandomInitSGD_pureSparseParity`)
     with kernel-proved Tier-A non-vacuity witness (`pureSparseParityRegime_witnessed`, backed by
     `SparseParity.kSparseRegion_wellPosedWitnessed`) and exact equivalence
     `openFrontier_iff_exists_budget_holds` to `OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset StatLean.StatisticalLearning
open OpenTheory.Foundations.Analysis.BooleanFourier
open OpenTheory.Objects OpenTheory.Objects.Optimizer OpenTheory.Objects.Architecture
open OpenTheory.Assumptions.Lattice OpenTheory.Assumptions.World OpenTheory.Assumptions.Learner
open OpenTheory.Assumptions.Learner.Optimizer OpenTheory.Assumptions.Instances
open OpenTheory.Problems
open OpenTheory.Theorems.Representation
open OpenTheory.Theorems.Limits.CSQAndFixedFeature
open scoped BigOperators Classical ENNReal

namespace OpenTheory.Theorems.Instances.SparseParity.FeatureLearning

/-! ## Section 1: Hypercube Bridge, `SmoothTwoLayerParams` & `staircaseActFn` -/

section SetupAndActivation

variable {d m : ℕ}

/-- Population 0-1 sign-classification risk on `{±1}^d` (matching `0 ≤ f x ↔ 0 ≤ g x`). -/
def popZeroOneRisk (f g : (Fin d → ZMod 2) → ℝ) : ℝ :=
  cubeExpect (fun x => if (0 ≤ f x ↔ 0 ≤ g x) then 0 else 1)

/-- `FeatureStep.inputEnergy` of any Boolean hypercube embedding `embedBool x` equals `d`. -/
theorem inputEnergy_embedBool (x : Fin d → ZMod 2) :
    inputEnergy (embedBool x) = (d : ℝ) := by
  unfold inputEnergy
  simp [embedBool_sq]

/-- Exact bridge from `BooleanFourier.walshChar` to `Assumptions.Instances.SparseParity.parityTarget`. -/
theorem walshChar_eq_parityTarget (S : Finset (Fin d)) (x : Fin d → ZMod 2) :
    walshChar S x = bitToSign (SparseParity.parityTarget d S x) :=
  walshChar_eq_bitToSign_sum S x

/-- `unifCube d` satisfies the canonical `Assumptions.World.Population.Uniform` predicate. -/
theorem unifCube_isUniform (d : ℕ) : Population.Uniform (unifCube d) := rfl

/-- Parameter bundle `(W₁, w₂)` for a biasless width-`m` two-layer scalar network on `ℝ^d`,
grounded on `Theorems.Representation.FeatureStep.{twoLayerShapes, packTwoLayer, twoLayerForward}`. -/
structure SmoothTwoLayerParams (d m : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  w₂ : Fin m → ℝ

/-- Discrete measurable space on `SmoothTwoLayerParams d m` (supporting Dirac parameter laws in
`Objects.Optimizer.Algorithm`). -/
instance instMeasurableSpaceSmoothTwoLayerParams (d m : ℕ) :
    MeasurableSpace (SmoothTwoLayerParams d m) := ⊤

instance instMeasurableSingletonClassSmoothTwoLayerParams (d m : ℕ) :
    MeasurableSingletonClass (SmoothTwoLayerParams d m) :=
  ⟨fun _ => trivial⟩

/-- Pack `SmoothTwoLayerParams d m` into the canonical TorchLean `TensorPack ℝ [[m, d], [1, m]]`. -/
def SmoothTwoLayerParams.toTensorPack (p : SmoothTwoLayerParams d m) :
    TorchLean.TensorPack ℝ (twoLayerShapes d m) :=
  packTwoLayer p.W₁ p.w₂

@[simp]
theorem SmoothTwoLayerParams.unpackW1_toTensorPack (p : SmoothTwoLayerParams d m) :
    unpackW1 p.toTensorPack = p.W₁ :=
  unpackW1_packTwoLayer p.W₁ p.w₂

@[simp]
theorem SmoothTwoLayerParams.unpackW2_toTensorPack (p : SmoothTwoLayerParams d m) :
    unpackW2 p.toTensorPack = p.w₂ :=
  unpackW2_packTwoLayer p.W₁ p.w₂

/-- Forward pass of `SmoothTwoLayerParams d m` with activation `σ : ℝ → ℝ`, directly delegating to
`Theorems.Representation.FeatureStep.twoLayerForward`. -/
def SmoothTwoLayerParams.forward (σ : ℝ → ℝ) (p : SmoothTwoLayerParams d m) (x : Fin d → ℝ) : ℝ :=
  twoLayerForward p.W₁ p.w₂ σ x

/-- Smooth, globally `2`-Lipschitz activation `σ(z) = sin z - cos z`, whose derivative
`σ'(z) = cos z + sin z` and value `σ(z)` evaluate identically to signed Walsh characters on
`{0, π/2}`-supported weight rows. -/
def staircaseActFn : ℝ → ℝ :=
  fun z => Real.sin z - Real.cos z

theorem staircaseActFn_differentiable : Differentiable ℝ staircaseActFn :=
  Real.differentiable_sin.sub Real.differentiable_cos

theorem staircaseActFn_lipschitz : LipschitzWith 2 staircaseActFn := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hs : |Real.sin x - Real.sin y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  have hc : |Real.cos x - Real.cos y| ≤ |x - y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y
  have htri : |(Real.sin x - Real.cos x) - (Real.sin y - Real.cos y)| ≤
      |Real.sin x - Real.sin y| + |Real.cos x - Real.cos y| := by
    have heq : (Real.sin x - Real.cos x) - (Real.sin y - Real.cos y) =
        (Real.sin x - Real.sin y) - (Real.cos x - Real.cos y) := by ring
    rw [heq]
    exact abs_sub _ _
  change |staircaseActFn x - staircaseActFn y| ≤ (2 : ℝ) * |x - y|
  unfold staircaseActFn
  linarith

theorem staircaseActFn_hasDerivAt (z : ℝ) :
    HasDerivAt staircaseActFn (Real.cos z + Real.sin z) z := by
  have h : HasDerivAt (fun t => Real.sin t - Real.cos t) (Real.cos z - -Real.sin z) z :=
    HasDerivAt.fun_sub (Real.hasDerivAt_sin z) (Real.hasDerivAt_cos z)
  exact h.congr_deriv (by ring)

theorem deriv_staircaseActFn (z : ℝ) :
    deriv staircaseActFn z = Real.cos z + Real.sin z :=
  (staircaseActFn_hasDerivAt z).deriv

/-! ## Section 2: Exact Character Identities & Leap-1 Staircase Parity Task -/

/-- Weight vector supported on `P ⊆ Fin d` with uniform magnitude `π / 2`. -/
def supportWeights (P : Finset (Fin d)) : Fin d → ℝ :=
  fun j => if j ∈ P then Real.pi / 2 else 0

theorem dot_supportWeights_embedBool (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    ∑ j : Fin d, supportWeights P j * embedBool x j =
      (Real.pi / 2) * ∑ j ∈ P, embedBool x j := by
  unfold supportWeights
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin d, (if j ∈ P then Real.pi / 2 else 0) * embedBool x j
        = ∑ j : Fin d, if j ∈ P then (Real.pi / 2) * embedBool x j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
    _ = ∑ j ∈ P, (Real.pi / 2) * embedBool x j := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem cos_add_pi_div_two_mul_bitToSign (θ : ℝ) (b : ZMod 2) :
    Real.cos (θ + (Real.pi / 2) * bitToSign b) = -bitToSign b * Real.sin θ := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero, mul_one, Real.cos_add_pi_div_two]
    ring
  · rw [bitToSign_one, mul_neg_one, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    ring

theorem sin_add_pi_div_two_mul_bitToSign (θ : ℝ) (b : ZMod 2) :
    Real.sin (θ + (Real.pi / 2) * bitToSign b) = bitToSign b * Real.cos θ := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [bitToSign_zero, mul_one, Real.sin_add_pi_div_two]
    ring
  · rw [bitToSign_one, mul_neg_one, ← sub_eq_add_neg, Real.sin_sub_pi_div_two]
    ring

/-- Simultaneous closed-form evaluation of `cos` and `sin` on `(π/2) ∑_{j ∈ P} x_j` for all
`x ∈ {±1}^d` and every subset `P ⊆ Fin d`. -/
theorem cos_sin_supportWeights (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    (Real.cos ((Real.pi / 2) * ∑ j ∈ P, embedBool x j) =
      if Even P.card then (-1 : ℝ) ^ (P.card / 2) * walshChar P x else 0) ∧
    (Real.sin ((Real.pi / 2) * ∑ j ∈ P, embedBool x j) =
      if Odd P.card then (-1 : ℝ) ^ (P.card / 2) * walshChar P x else 0) := by
  induction P using Finset.induction_on with
  | empty =>
    simp [walshChar_empty]
  | insert a s ha ih =>
    obtain ⟨ihc, ihs⟩ := ih
    have hsum : (Real.pi / 2) * ∑ j ∈ insert a s, embedBool x j =
        (Real.pi / 2) * ∑ j ∈ s, embedBool x j + (Real.pi / 2) * bitToSign (x a) := by
      rw [Finset.sum_insert ha]
      simp only [embedBool]
      ring
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    have hwalsh : walshChar (insert a s) x = bitToSign (x a) * walshChar s x := by
      unfold walshChar
      rw [Finset.prod_insert ha]
      rfl
    rw [hsum, cos_add_pi_div_two_mul_bitToSign, sin_add_pi_div_two_mul_bitToSign,
      ihc, ihs, hcard, hwalsh]
    rcases Nat.even_or_odd s.card with hev | hodd
    · have hne_odd : ¬Odd s.card := Nat.not_odd_iff_even.mpr hev
      have hsucc_odd : Odd (s.card + 1) := hev.add_one
      have hsucc_ne_even : ¬Even (s.card + 1) := Nat.not_even_iff_odd.mpr hsucc_odd
      have hdiv : (s.card + 1) / 2 = s.card / 2 := by
        obtain ⟨k, hk⟩ := hev
        omega
      simp only [hev, hne_odd, hsucc_odd, hsucc_ne_even, ite_true, ite_false, hdiv]
      constructor <;> ring
    · have hne_even : ¬Even s.card := Nat.not_even_iff_odd.mpr hodd
      have hsucc_even : Even (s.card + 1) := hodd.add_one
      have hsucc_ne_odd : ¬Odd (s.card + 1) := Nat.not_odd_iff_even.mpr hsucc_even
      have hdiv : (s.card + 1) / 2 = s.card / 2 + 1 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      simp only [hodd, hne_even, hsucc_even, hsucc_ne_odd, ite_true, ite_false, hdiv, pow_succ]
      constructor <;> ring

/-- Exact derivative identity: on any `{0, π/2}`-supported weight row `supportWeights P`,
`σ'(w_P · x) = (-1)^(|P| / 2) χ_P(x)` identically for every `x ∈ {±1}^d`. -/
theorem staircaseActFn_deriv_supportWeights (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    deriv staircaseActFn (∑ j : Fin d, supportWeights P j * embedBool x j) =
      (-1 : ℝ) ^ (P.card / 2) * walshChar P x := by
  rw [deriv_staircaseActFn, dot_supportWeights_embedBool]
  obtain ⟨hc, hs⟩ := cos_sin_supportWeights P x
  rw [hc, hs]
  rcases Nat.even_or_odd P.card with hev | hodd
  · have hne : ¬Odd P.card := Nat.not_odd_iff_even.mpr hev
    simp [hev, hne]
  · have hne : ¬Even P.card := Nat.not_even_iff_odd.mpr hodd
    simp [hodd, hne]

/-- Exact activation value identity: on any `{0, π/2}`-supported weight row `supportWeights P`,
`σ(w_P · x) = (-1)^((|P| + 1) / 2 + 1) χ_P(x)` identically for every `x ∈ {±1}^d`. -/
theorem staircaseActFn_val_supportWeights (P : Finset (Fin d)) (x : Fin d → ZMod 2) :
    staircaseActFn (∑ j : Fin d, supportWeights P j * embedBool x j) =
      (-1 : ℝ) ^ ((P.card + 1) / 2 + 1) * walshChar P x := by
  change Real.sin _ - Real.cos _ = _
  rw [dot_supportWeights_embedBool]
  obtain ⟨hc, hs⟩ := cos_sin_supportWeights P x
  rw [hc, hs]
  rcases Nat.even_or_odd P.card with hev | hodd
  · have hne : ¬Odd P.card := Nat.not_odd_iff_even.mpr hev
    have hdiv : (P.card + 1) / 2 + 1 = P.card / 2 + 1 := by
      obtain ⟨k, hk⟩ := hev
      omega
    simp only [hev, hne, ite_true, ite_false, hdiv, pow_succ]
    ring
  · have hne : ¬Even P.card := Nat.not_even_iff_odd.mpr hodd
    have hdiv : (P.card + 1) / 2 + 1 = P.card / 2 + 2 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    simp only [hodd, hne, ite_true, ite_false, hdiv, pow_succ]
    ring

/-! ### Leap-1 Staircase Parity Task (Abbe–Boix-Adserà–Misiakiewicz) -/

/-- The prefix of length `r` (first `r` coordinates `s 0, ..., s (r - 1)`) of an ordered support
`s : Fin k ↪ Fin d`. -/
def prefixFinset {k : ℕ} (s : Fin k ↪ Fin d) (r : ℕ) : Finset (Fin d) :=
  (Finset.univ.filter fun t : Fin k => t.val < r).image s

/-- The full support set `S = {s 0, ..., s (k - 1)}` of an ordered `k`-staircase. -/
def staircaseSupport {k : ℕ} (s : Fin k ↪ Fin d) : Finset (Fin d) :=
  Finset.univ.image s

/-- The Abbe–Boix-Adserà–Misiakiewicz leap-1 staircase target of degree `k` on `{±1}^d`:
`f_{s, α}(x) = ∑_{r : Fin k} α r * ∏_{t ≤ r} x_{s t}`. -/
def staircaseTarget {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ) (x : Fin d → ZMod 2) : ℝ :=
  ∑ r : Fin k, α r * walshChar (prefixFinset s (r.val + 1)) x

theorem mem_prefixFinset_iff {k : ℕ} (s : Fin k ↪ Fin d) (r : ℕ) (j : Fin d) :
    j ∈ prefixFinset s r ↔ ∃ t : Fin k, t.val < r ∧ s t = j := by
  simp [prefixFinset]

theorem prefixFinset_zero {k : ℕ} (s : Fin k ↪ Fin d) :
    prefixFinset s 0 = ∅ := by
  ext j
  simp [mem_prefixFinset_iff]

theorem prefixFinset_full {k : ℕ} (s : Fin k ↪ Fin d) :
    prefixFinset s k = staircaseSupport s := by
  ext j
  simp only [mem_prefixFinset_iff, staircaseSupport, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, _, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨t, t.isLt, ht⟩⟩

theorem prefixFinset_succ {k : ℕ} (s : Fin k ↪ Fin d) (r : Fin k) :
    prefixFinset s (r.val + 1) = insert (s r) (prefixFinset s r.val) := by
  ext j
  simp only [mem_prefixFinset_iff, Finset.mem_insert]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases heq : t.val = r.val
    · left
      exact congrArg s (Fin.ext heq)
    · right
      exact ⟨t, by omega, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨r, Nat.lt_succ_self r.val, rfl⟩
    · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩

theorem notMem_prefixFinset_self {k : ℕ} (s : Fin k ↪ Fin d) (r : Fin k) :
    s r ∉ prefixFinset s r.val := by
  rw [mem_prefixFinset_iff]
  rintro ⟨t, ht, hst⟩
  have htr : t = r := s.injective hst
  subst htr
  omega

theorem card_prefixFinset {k : ℕ} (s : Fin k ↪ Fin d) {r : ℕ} (hr : r ≤ k) :
    (prefixFinset s r).card = r := by
  induction r with
  | zero => simp [prefixFinset_zero]
  | succ r ih =>
    have hrk : r < k := Nat.lt_of_succ_le hr
    rw [prefixFinset_succ s ⟨r, hrk⟩,
      Finset.card_insert_of_notMem (notMem_prefixFinset_self s ⟨r, hrk⟩), ih (Nat.le_of_lt hrk)]

theorem card_staircaseSupport {k : ℕ} (s : Fin k ↪ Fin d) :
    (staircaseSupport s).card = k := by
  rw [← prefixFinset_full s]
  exact card_prefixFinset s le_rfl

theorem prefixFinset_injective {k : ℕ} (s : Fin k ↪ Fin d) :
    Function.Injective (fun r : Fin k => prefixFinset s (r.val + 1)) := by
  intro r₁ r₂ h
  have hc := congrArg Finset.card h
  rw [card_prefixFinset s (Nat.succ_le_of_lt r₁.isLt),
    card_prefixFinset s (Nat.succ_le_of_lt r₂.isLt)] at hc
  exact Fin.ext (Nat.succ.inj hc)

theorem staircaseTarget_junta {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ) :
    Task.Junta (staircaseSupport s) (staircaseTarget s α) := by
  intro x x' hxx'
  unfold staircaseTarget
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  unfold walshChar
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjS : j ∈ staircaseSupport s := by
    rw [mem_prefixFinset_iff] at hj
    obtain ⟨t, _, rfl⟩ := hj
    exact Finset.mem_image_of_mem s (Finset.mem_univ t)
  simp [embedBool, hxx' j hjS]

theorem abs_staircaseTarget_le {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (x : Fin d → ZMod 2) :
    |staircaseTarget s α x| ≤ ∑ r : Fin k, |α r| := by
  unfold staircaseTarget
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [abs_mul, abs_walshChar, mul_one]

/-- Exact population correlation of the staircase target with the stage-`r` activation derivative
times coordinate `j`: `(-1)^(r/2) * α r` on the next undiscovered coordinate `j = s r`, and
identically `0` on every other undiscovered coordinate `j ∉ prefixFinset s (r + 1)`. -/
theorem staircase_stage_correlation_exact {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (r : Fin k) (j : Fin d) (hj : j ∉ prefixFinset s r.val) :
    cubeExpect (fun x =>
      staircaseTarget s α x *
        deriv staircaseActFn (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool x u) *
        embedBool x j) =
      if j = s r then (-1 : ℝ) ^ (r.val / 2) * α r else 0 := by
  have hcard : (prefixFinset s r.val).card = r.val := card_prefixFinset s (Nat.le_of_lt r.isLt)
  have hrew : ∀ x : Fin d → ZMod 2,
      staircaseTarget s α x *
        deriv staircaseActFn (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool x u) *
        embedBool x j =
      ∑ m : Fin k, ((-1 : ℝ) ^ (r.val / 2) * α m) *
        (walshChar (prefixFinset s (m.val + 1)) x *
          walshChar (insert j (prefixFinset s r.val)) x) := by
    intro x
    rw [staircaseActFn_deriv_supportWeights, hcard]
    unfold staircaseTarget
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hins : walshChar (insert j (prefixFinset s r.val)) x =
        embedBool x j * walshChar (prefixFinset s r.val) x := by
      unfold walshChar
      exact Finset.prod_insert hj
    rw [hins]
    ring
  simp_rw [hrew]
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  by_cases hjs : j = s r
  · subst hjs
    rw [ite_eq_left rfl, ← prefixFinset_succ s r]
    rw [Finset.sum_eq_single r]
    · simp
    · intro m _ hm
      have hne : prefixFinset s (m.val + 1) ≠ prefixFinset s (r.val + 1) :=
        fun h => hm (prefixFinset_injective s h)
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  · rw [ite_eq_right (fun h => hjs h)]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : prefixFinset s (m.val + 1) ≠ insert j (prefixFinset s r.val) := by
      intro heq
      have hcm := congrArg Finset.card heq
      rw [card_prefixFinset s (Nat.succ_le_of_lt m.isLt), Finset.card_insert_of_notMem hj, hcard] at hcm
      have hmr : m = r := Fin.ext (Nat.succ.inj hcm)
      subst hmr
      rw [prefixFinset_succ s m] at heq
      have hmem : s m ∈ insert j (prefixFinset s m.val) := by
        rw [← heq]
        exact Finset.mem_insert_self (s m) _
      rcases Finset.mem_insert.mp hmem with hsm | hsm
      · exact hjs hsm.symm
      · exact notMem_prefixFinset_self s m hsm
    simp [hne]

/-- Exact population correlation of the staircase target with the learned `r`-th hidden neuron
activation `σ(w_{P_{r+1}} · x)`: equals `(-1)^((r + 2) / 2 + 1) * α r`. -/
theorem staircase_readout_correlation_exact {k : ℕ} (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (r : Fin k) :
    cubeExpect (fun x =>
      staircaseTarget s α x *
        staircaseActFn (∑ u : Fin d, supportWeights (prefixFinset s (r.val + 1)) u * embedBool x u)) =
      (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r := by
  have hcard : (prefixFinset s (r.val + 1)).card = r.val + 1 :=
    card_prefixFinset s (Nat.succ_le_of_lt r.isLt)
  have hrew : ∀ x : Fin d → ZMod 2,
      staircaseTarget s α x *
        staircaseActFn (∑ u : Fin d, supportWeights (prefixFinset s (r.val + 1)) u * embedBool x u) =
      ∑ m : Fin k, ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α m) *
        (walshChar (prefixFinset s (m.val + 1)) x *
          walshChar (prefixFinset s (r.val + 1)) x) := by
    intro x
    rw [staircaseActFn_val_supportWeights, hcard]
    unfold staircaseTarget
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp_rw [hrew]
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  rw [Finset.sum_eq_single r]
  · simp
  · intro m _ hm
    have hne : prefixFinset s (m.val + 1) ≠ prefixFinset s (r.val + 1) :=
      fun h => hm (prefixFinset_injective s h)
    simp [hne]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- For any odd `k`, the unit leap-1 staircase `α_r = 1` evaluates to an odd integer on every
Boolean input `x ∈ {±1}^d`, hence enjoys uniform margin `|f(x)| ≥ 1` everywhere. -/
theorem odd_unit_staircase_margin_ge_one {k : ℕ} (hk : Odd k) (s : Fin k ↪ Fin d)
    (x : Fin d → ZMod 2) :
    1 ≤ |staircaseTarget s (fun _ => 1) x| := by
  have hwalsh_int : ∀ S : Finset (Fin d), ∃ z : ℤ, Odd z ∧ walshChar S x = (z : ℝ) := by
    intro S
    rw [walshChar_eq_parityTarget]
    rcases zmod2_eq_zero_or_one (SparseParity.parityTarget d S x) with h0 | h1
    · rw [h0, bitToSign_zero]
      exact ⟨1, ⟨0, by omega⟩, by norm_num⟩
    · rw [h1, bitToSign_one]
      exact ⟨-1, ⟨-1, by omega⟩, by norm_num⟩
  choose z hz_odd hz_eq using fun r : Fin k => hwalsh_int (prefixFinset s (r.val + 1))
  have hsum_eq : staircaseTarget s (fun _ => 1) x = ((∑ r : Fin k, z r : ℤ) : ℝ) := by
    unfold staircaseTarget
    push_cast
    refine Finset.sum_congr rfl fun r _ => by rw [one_mul, hz_eq r]
  have hsum_odd : Odd (∑ r : Fin k, z r) := by
    have hmod : (∑ r : Fin k, z r) % 2 = (k : ℤ) % 2 := by
      rw [Finset.sum_int_mod]
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin k)), z r % 2 = 1 := fun r _ =>
        Int.odd_iff.mp (hz_odd r)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hk_int : Odd (k : ℤ) := by
      obtain ⟨m, rfl⟩ := hk
      exact ⟨m, by push_cast; ring⟩
    rw [Int.odd_iff, hmod]
    exact Int.odd_iff.mp hk_int
  have hne0 : (∑ r : Fin k, z r) ≠ 0 := by
    intro h0
    have h1 := Int.odd_iff.mp hsum_odd
    rw [h0] at h1
    omega
  have habs_int : (1 : ℤ) ≤ |∑ r : Fin k, z r| := Int.one_le_abs hne0
  rw [hsum_eq, ← Int.cast_abs]
  exact_mod_cast habs_int

end SetupAndActivation

/-! ## Section 3: Exact `HasDerivAt` Empirical Gradients, `S`-Blind Training & `AlgoEquivariant` -/

section EmpiricalGradientsAndAlgorithm

variable {d m n : ℕ}

/-- Empirical half-squared `LossAtom.mse` loss of `SmoothTwoLayerParams d m` on a finite Boolean
dataset `D : Fin n → (Fin d → ZMod 2) × ℝ`, directly reusing `FeatureStep.halfSqLoss`. -/
def empLoss (σ : ℝ → ℝ) (D : Fin n → (Fin d → ZMod 2) × ℝ)
    (p : SmoothTwoLayerParams d m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, halfSqLoss (p.forward σ (embedBool (D i).1)) (D i).2

/-- Replace a single first-layer entry `(a, j)` of `SmoothTwoLayerParams d m`. -/
def replaceW1 (p : SmoothTwoLayerParams d m) (a : Fin m) (j : Fin d) (t : ℝ) :
    SmoothTwoLayerParams d m :=
  { p with W₁ := replaceEntry p.W₁ a j t }

/-- Replace a single readout weight `w₂ r` of `SmoothTwoLayerParams d m`. -/
def replaceW2 (p : SmoothTwoLayerParams d m) (r : Fin m) (t : ℝ) :
    SmoothTwoLayerParams d m :=
  { p with w₂ := fun b => if b = r then t else p.w₂ b }

/-- Analytical first-layer partial derivative `∂ empLoss / ∂ W₁_{a, j}`. -/
def empLossGradW1 (σ : ℝ → ℝ) (D : Fin n → (Fin d → ZMod 2) × ℝ)
    (p : SmoothTwoLayerParams d m) (a : Fin m) (j : Fin d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    outputResidual p.W₁ p.w₂ σ (embedBool (D i).1) (D i).2 *
      p.w₂ a * deriv σ (preactivation p.W₁ (embedBool (D i).1) a) *
      embedBool (D i).1 j

/-- Analytical readout partial derivative `∂ empLoss / ∂ w₂_r`. -/
def empLossGradW2 (σ : ℝ → ℝ) (D : Fin n → (Fin d → ZMod 2) × ℝ)
    (p : SmoothTwoLayerParams d m) (r : Fin m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    outputResidual p.W₁ p.w₂ σ (embedBool (D i).1) (D i).2 *
      σ (preactivation p.W₁ (embedBool (D i).1) r)

/-- Genuine calculus verification (`HasDerivAt`) of `empLossGradW1` directly via
`Theorems.Representation.FeatureStep.loss_hasDerivAt_entry`. -/
theorem empLoss_hasDerivAt_W1 {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (p : SmoothTwoLayerParams d m)
    (a : Fin m) (j : Fin d) :
    HasDerivAt (fun t => empLoss σ D (replaceW1 p a j t))
      (empLossGradW1 σ D p a j) (p.W₁ a j) := by
  unfold empLoss empLossGradW1 replaceW1 SmoothTwoLayerParams.forward
  have hsum : HasDerivAt
      (fun t => ∑ i : Fin n,
        halfSqLoss (twoLayerForward (replaceEntry p.W₁ a j t) p.w₂ σ (embedBool (D i).1)) (D i).2)
      (∑ i : Fin n,
        outputResidual p.W₁ p.w₂ σ (embedBool (D i).1) (D i).2 *
          p.w₂ a * deriv σ (preactivation p.W₁ (embedBool (D i).1) a) *
          embedBool (D i).1 j)
      (p.W₁ a j) :=
    HasDerivAt.fun_sum fun i _ =>
      loss_hasDerivAt_entry p.W₁ p.w₂ σ (embedBool (D i).1) (D i).2 a j (hσ _)
  exact HasDerivAt.const_mul (n : ℝ)⁻¹ hsum

theorem replaceW2_self (p : SmoothTwoLayerParams d m) (r : Fin m) :
    replaceW2 p r (p.w₂ r) = p := by
  cases p
  simp only [replaceW2]
  congr
  ext b
  split_ifs with h
  · rw [h]
  · rfl

theorem forward_replaceW2 (σ : ℝ → ℝ) (p : SmoothTwoLayerParams d m) (r : Fin m)
    (t : ℝ) (x : Fin d → ℝ) :
    (replaceW2 p r t).forward σ x =
      p.forward σ x + (t - p.w₂ r) * σ (preactivation p.W₁ x r) := by
  unfold SmoothTwoLayerParams.forward twoLayerForward replaceW2
  dsimp only
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_eq_single (s := Finset.univ) r
    (f := fun k => (if k = r then t else p.w₂ k) * σ (preactivation p.W₁ x k) -
      p.w₂ k * σ (preactivation p.W₁ x k))
    (fun k _ hk => by
      rw [ite_eq_right hk]
      ring)
    (fun h => absurd (Finset.mem_univ r) h)
  rw [hsum, ite_eq_left rfl]
  ring

theorem forward_hasDerivAt_W2 (σ : ℝ → ℝ) (p : SmoothTwoLayerParams d m) (r : Fin m)
    (x : Fin d → ℝ) :
    HasDerivAt (fun t => (replaceW2 p r t).forward σ x)
      (σ (preactivation p.W₁ x r)) (p.w₂ r) := by
  have hfun : (fun t => (replaceW2 p r t).forward σ x) =
      fun t => p.forward σ x + (t - p.w₂ r) * σ (preactivation p.W₁ x r) := by
    ext t
    exact forward_replaceW2 σ p r t x
  rw [hfun]
  have hsub : HasDerivAt (fun t => t - p.w₂ r) 1 (p.w₂ r) :=
    HasDerivAt.sub_const (p.w₂ r) (hasDerivAt_id (p.w₂ r))
  have hmul : HasDerivAt (fun t => (t - p.w₂ r) * σ (preactivation p.W₁ x r))
      (σ (preactivation p.W₁ x r)) (p.w₂ r) := by
    simpa using HasDerivAt.mul_const hsub (σ (preactivation p.W₁ x r))
  exact HasDerivAt.const_add (p.forward σ x) hmul

/-- Genuine calculus verification (`HasDerivAt`) of `empLossGradW2` directly via
`Theorems.Representation.FeatureStep.halfSqLoss_hasDerivAt`. -/
theorem empLoss_hasDerivAt_W2 (σ : ℝ → ℝ) (D : Fin n → (Fin d → ZMod 2) × ℝ)
    (p : SmoothTwoLayerParams d m) (r : Fin m) :
    HasDerivAt (fun t => empLoss σ D (replaceW2 p r t))
      (empLossGradW2 σ D p r) (p.w₂ r) := by
  unfold empLoss empLossGradW2
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun t => halfSqLoss ((replaceW2 p r t).forward σ (embedBool (D i).1)) (D i).2)
      (outputResidual p.W₁ p.w₂ σ (embedBool (D i).1) (D i).2 *
        σ (preactivation p.W₁ (embedBool (D i).1) r))
      (p.w₂ r) := by
    intro i
    have hf := forward_hasDerivAt_W2 σ p r (embedBool (D i).1)
    have hpt : (replaceW2 p r (p.w₂ r)).forward σ (embedBool (D i).1) =
        p.forward σ (embedBool (D i).1) :=
      congrArg (fun q : SmoothTwoLayerParams d m => q.forward σ (embedBool (D i).1))
        (replaceW2_self p r)
    have hs : HasDerivAt (fun z => halfSqLoss z (D i).2)
        (outputResidual p.W₁ p.w₂ σ (embedBool (D i).1) (D i).2)
        (p.forward σ (embedBool (D i).1)) := by
      simpa [outputResidual, SmoothTwoLayerParams.forward] using
        halfSqLoss_hasDerivAt (D i).2 (p.forward σ (embedBool (D i).1))
    have hcomp := HasDerivAt.comp_of_eq (p.w₂ r) hs hf hpt.symm
    simpa [Function.comp_def] using hcomp
  exact HasDerivAt.const_mul (n : ℝ)⁻¹ (HasDerivAt.fun_sum fun i _ => hterm i)

/-- Symmetrized 2-neuron probe parameters (width `2`, mirrored readouts `+1/2, -1/2`, zero initial
forward output on every input, matching the `ABCParam.mupAbsorbed` feature-learning regime). -/
def probeParams (w : Fin d → ℝ) : SmoothTwoLayerParams d 2 where
  W₁ := fun _ j => w j
  w₂ := fun i => if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

theorem probeParams_forward_zero (σ : ℝ → ℝ) (w : Fin d → ℝ) (x : Fin d → ℝ) :
    (probeParams w).forward σ x = 0 := by
  unfold SmoothTwoLayerParams.forward twoLayerForward probeParams preactivation
  simp [Fin.sum_univ_two]

/-- Connection to `Theorems.Representation.FeatureStep` and `ABCParam.mupAbsorbed`:
a single-sample first-layer step with the `μP` feature-learning rate
`abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d 2)) 1 = 2` on `probeParams (supportWeights P)`
moves the probe preactivation by the exact width-independent shift
`y * (-1)^(|P| / 2) * χ_P(x) * d`. -/
theorem probeParams_singleSample_preactivation_shift (P : Finset (Fin d))
    (x : Fin d → ZMod 2) (y : ℝ) :
    preactivation
        (firstLayerStep (probeParams (supportWeights P)).W₁ (probeParams (supportWeights P)).w₂
          staircaseActFn (embedBool x) y
          (abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d 2)) 1))
        (embedBool x) 0 -
      preactivation (probeParams (supportWeights P)).W₁ (embedBool x) 0 =
      y * ((-1 : ℝ) ^ (P.card / 2) * walshChar P x) * (d : ℝ) := by
  rw [preactivation_step, abcFirstLr_mupAbsorbed, inputEnergy_embedBool]
  have hres : outputResidual (probeParams (supportWeights P)).W₁
      (probeParams (supportWeights P)).w₂ staircaseActFn (embedBool x) y = -y := by
    unfold outputResidual
    change (probeParams (supportWeights P)).forward staircaseActFn (embedBool x) - y = -y
    rw [probeParams_forward_zero, zero_sub]
  have hw2 : (probeParams (supportWeights P)).w₂ 0 = (1 / 2 : ℝ) := by simp [probeParams]
  have hder : deriv staircaseActFn
      (preactivation (probeParams (supportWeights P)).W₁ (embedBool x) 0) =
      (-1 : ℝ) ^ (P.card / 2) * walshChar P x :=
    staircaseActFn_deriv_supportWeights P x
  rw [hres, hw2, hder]
  push_cast
  ring

/-- Negative empirical gradient step in coordinate `j` using the `μP` feature-learning rate
`abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d 2)) 1 = 2`. -/
def empGradStepCoord (D : Fin n → (Fin d → ZMod 2) × ℝ) (w : Fin d → ℝ) (j : Fin d) : ℝ :=
  -abcFirstLr (ABCParam.mupAbsorbed (twoLayerShapes d 2)) 1 *
    empLossGradW1 staircaseActFn D (probeParams w) 0 j

theorem empGradStepCoord_eq (D : Fin n → (Fin d → ZMod 2) × ℝ) (w : Fin d → ℝ) (j : Fin d) :
    empGradStepCoord D w j =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (D i).2 * deriv staircaseActFn (∑ u : Fin d, w u * embedBool (D i).1 u) *
          embedBool (D i).1 j := by
  unfold empGradStepCoord empLossGradW1 outputResidual preactivation
  rw [abcFirstLr_mupAbsorbed]
  have hW2 : (probeParams w).w₂ 0 = (1 / 2 : ℝ) := by simp [probeParams]
  have hW1 : ∀ u, (probeParams w).W₁ 0 u = w u := fun _ => rfl
  have hfwd : ∀ x, twoLayerForward (probeParams w).W₁ (probeParams w).w₂ staircaseActFn x = 0 :=
    fun x => probeParams_forward_zero staircaseActFn w x
  rw [hW2]
  simp_rw [hfwd, zero_sub, hW1]
  have hterm : ∀ i : Fin n,
      -(D i).2 * (1 / 2 : ℝ) * deriv staircaseActFn (∑ u : Fin d, w u * embedBool (D i).1 u) *
        embedBool (D i).1 j =
      (-(1 / 2 : ℝ)) *
        ((D i).2 * deriv staircaseActFn (∑ u : Fin d, w u * embedBool (D i).1 u) *
          embedBool (D i).1 j) := fun i => by ring
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  ring

/-- Raw un-thresholded 1-step empirical GD first-layer weight vector from `S`-blind zero init. -/
def rawOneStepW1 (D : Fin n → (Fin d → ZMod 2) × ℝ) : Fin d → ℝ :=
  fun j => empGradStepCoord D (fun _ => 0) j

theorem rawOneStepW1_eq (D : Fin n → (Fin d → ZMod 2) × ℝ) (j : Fin d) :
    rawOneStepW1 D j = (n : ℝ)⁻¹ * ∑ i : Fin n, (D i).2 * embedBool (D i).1 j := by
  unfold rawOneStepW1
  rw [empGradStepCoord_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : (∑ u : Fin d, (0 : ℝ) * embedBool (D i).1 u) = 0 := by simp
  rw [h0, deriv_staircaseActFn, Real.cos_zero, Real.sin_zero, add_zero, mul_one]

/-- One round of `S`-blind thresholded-normalized empirical gradient feature discovery:
already-active coordinates stay locked at `π / 2`, while inactive coordinates whose empirical
gradient magnitude exceeds `τ` activate to `π / 2`. -/
def discoverStep (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun j =>
    if w j ≠ 0 then w j
    else if τ < |empGradStepCoord D w j| then Real.pi / 2
    else 0

/-- First-layer feature vector after `r` `S`-blind gradient discovery rounds from zero init `0`. -/
def learnedWeightsAfter (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : ℕ → (Fin d → ℝ)
  | 0 => fun _ => 0
  | r + 1 => discoverStep D τ (learnedWeightsAfter D τ r)

/-- Assembled `k × d` learned first-layer weight matrix: neuron `r` holds the feature row after
`r + 1` discovery rounds. -/
def learnedW1 (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  fun r j => learnedWeightsAfter D τ (r.val + 1) j

/-- Intermediate parameters with learned first layer `learnedW1` and zero-initialized readout. -/
def learnedBackbone (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) :
    SmoothTwoLayerParams d k where
  W₁ := learnedW1 k D τ
  w₂ := 0

theorem learnedBackbone_forward_zero (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ)
    (x : Fin d → ℝ) :
    (learnedBackbone k D τ).forward staircaseActFn x = 0 := by
  unfold SmoothTwoLayerParams.forward twoLayerForward learnedBackbone
  simp

/-- Readout weights obtained by one exact empirical `HasDerivAt` gradient descent step
(learning rate `1`) from `w₂ = 0` on the learned (non-oracle) hidden features. -/
def learnedW2 (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) : Fin k → ℝ :=
  fun r => 0 - 1 * empLossGradW2 staircaseActFn D (learnedBackbone k D τ) r

theorem learnedW2_eq (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (r : Fin k) :
    learnedW2 k D τ r =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (D i).2 *
          staircaseActFn (∑ u : Fin d, learnedW1 k D τ r u * embedBool (D i).1 u) := by
  unfold learnedW2 empLossGradW2 outputResidual preactivation
  have hfwd : ∀ x, twoLayerForward (learnedBackbone k D τ).W₁ (learnedBackbone k D τ).w₂
      staircaseActFn x = 0 := fun x => learnedBackbone_forward_zero k D τ x
  simp only [hfwd, zero_sub, one_mul, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  rfl

/-- End-to-end trained width-`k` two-layer network parameters (`SmoothTwoLayerParams d k`), trained
purely from `D` via `k` `S`-blind first-layer empirical GD steps followed by 1 empirical readout
GD step. -/
def trainedStaircaseParams (k : ℕ) (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) :
    SmoothTwoLayerParams d k where
  W₁ := learnedW1 k D τ
  w₂ := learnedW2 k D τ

/-! ### Formal `S`-Blindness Certificate (Pointwise & Canonical `AlgoEquivariant`) -/

/-- Permute the `d` coordinates of a Boolean input by `π : Equiv.Perm (Fin d)`. -/
def permuteInput (π : Equiv.Perm (Fin d)) (x : Fin d → ZMod 2) : Fin d → ZMod 2 :=
  fun j => x (π j)

/-- Permute the `d` input coordinates of every example in a finite dataset `D`. -/
def permuteDataset (π : Equiv.Perm (Fin d)) (D : Fin n → (Fin d → ZMod 2) × ℝ) :
    Fin n → (Fin d → ZMod 2) × ℝ :=
  fun i => (permuteInput π (D i).1, (D i).2)

/-- Permute the first-layer input columns of `SmoothTwoLayerParams d m` by `π : Equiv.Perm (Fin d)`. -/
def permuteParams (π : Equiv.Perm (Fin d)) (p : SmoothTwoLayerParams d m) :
    SmoothTwoLayerParams d m where
  W₁ := fun a j => p.W₁ a (π j)
  w₂ := p.w₂

theorem empGradStepCoord_permute (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (w : Fin d → ℝ) (j : Fin d) :
    empGradStepCoord (permuteDataset π D) (fun u => w (π u)) j =
      empGradStepCoord D w (π j) := by
  rw [empGradStepCoord_eq, empGradStepCoord_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdot : (∑ u : Fin d, w (π u) * embedBool (permuteInput π (D i).1) u) =
      ∑ u : Fin d, w u * embedBool (D i).1 u :=
    Equiv.sum_comp π (fun u => w u * embedBool (D i).1 u)
  simp only [permuteDataset, hdot]
  rfl

theorem learnedWeightsAfter_permute (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (r : ℕ) :
    learnedWeightsAfter (permuteDataset π D) τ r =
      fun j => learnedWeightsAfter D τ r (π j) := by
  induction r with
  | zero =>
    funext j
    rfl
  | succ r ih =>
    funext j
    unfold learnedWeightsAfter discoverStep
    rw [ih, empGradStepCoord_permute]

/-- Exact parameter-space equivariance of `trainedStaircaseParams` under coordinate permutations. -/
theorem trainedStaircaseParams_permute (k : ℕ) (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) :
    trainedStaircaseParams k (permuteDataset π D) τ =
      permuteParams π (trainedStaircaseParams k D τ) := by
  have hW1 : learnedW1 k (permuteDataset π D) τ = fun r j => learnedW1 k D τ r (π j) := by
    ext r j
    unfold learnedW1
    rw [learnedWeightsAfter_permute]
  have hdot : ∀ (r : Fin k) (z : Fin d → ZMod 2),
      (∑ u : Fin d, learnedW1 k (permuteDataset π D) τ r u * embedBool (permuteInput π z) u) =
        ∑ u : Fin d, learnedW1 k D τ r u * embedBool z u := by
    intro r z
    rw [hW1]
    exact Equiv.sum_comp π (fun u => learnedW1 k D τ r u * embedBool z u)
  have hW2 : learnedW2 k (permuteDataset π D) τ = learnedW2 k D τ := by
    ext r
    rw [learnedW2_eq, learnedW2_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [permuteDataset, hdot]
  cases h1 : trainedStaircaseParams k (permuteDataset π D) τ with
  | mk W₁' w₂' =>
    have hW1' : W₁' = learnedW1 k (permuteDataset π D) τ :=
      congrArg SmoothTwoLayerParams.W₁ h1.symm
    have hw2' : w₂' = learnedW2 k (permuteDataset π D) τ :=
      congrArg SmoothTwoLayerParams.w₂ h1.symm
    subst hW1' hw2'
    simp only [permuteParams, trainedStaircaseParams, hW1, hW2]

/-- **Formal `S`-Blindness Certificate (Inference Equivariance)**: for EVERY coordinate permutation
`π ∈ Equiv.Perm (Fin d)`, EVERY dataset `D`, and EVERY input `x`, permuting input coordinates
commutes identically with training and inference of `trainedStaircaseParams`. -/
theorem trainedStaircaseParams_permute_equivariant (k : ℕ) (π : Equiv.Perm (Fin d))
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ) (x : Fin d → ZMod 2) :
    (trainedStaircaseParams k (permuteDataset π D) τ).forward staircaseActFn
        (embedBool (permuteInput π x)) =
      (trainedStaircaseParams k D τ).forward staircaseActFn (embedBool x) := by
  rw [trainedStaircaseParams_permute]
  unfold SmoothTwoLayerParams.forward twoLayerForward permuteParams preactivation
  dsimp only
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 2
  exact Equiv.sum_comp π (fun u => (trainedStaircaseParams k D τ).W₁ r u * embedBool x u)

/-- Package `trainedStaircaseParams` as a canonical `Objects.Optimizer.Algorithm` (`t = 0` at zero
initialization `⟨0, 0⟩`, `t ≥ 1` at the trained parameter state). -/
def trainedStaircaseAlgorithm (k : ℕ) (τ : ℝ) :
    Algorithm ℕ (Fin n → (Fin d → ZMod 2) × ℝ)
      (SmoothTwoLayerParams d k) (SmoothTwoLayerParams d k) where
  init := Measure.dirac ⟨0, 0⟩
  stateLaw := fun D t =>
    if t = 0 then Measure.dirac ⟨0, 0⟩ else Measure.dirac (trainedStaircaseParams k D τ)
  stateLaw_zero := fun _ => by simp
  params := id

/-- **Canonical `Assumptions.Learner.Optimizer.AlgoEquivariant` Certificate**:
`trainedStaircaseAlgorithm k τ` satisfies `AlgoEquivariant permuteDataset permuteParams` under
the full symmetric group `Equiv.Perm (Fin d)`. -/
theorem trainedStaircaseAlgorithm_equivariant (k : ℕ) (τ : ℝ) :
    AlgoEquivariant (G := Equiv.Perm (Fin d)) (permuteDataset (n := n)) (permuteParams (m := k))
      (trainedStaircaseAlgorithm (d := d) (n := n) k τ) := by
  intro π D t
  have hmeas : Measurable (permuteParams (d := d) (m := k) π) := fun _ _ => trivial
  by_cases ht : t = 0
  · subst ht
    simp only [trainedStaircaseAlgorithm, ↓reduceIte, Measure.map_dirac' hmeas]
    rfl
  · simp only [trainedStaircaseAlgorithm, ht, ↓reduceIte, Measure.map_dirac' hmeas]
    rw [trainedStaircaseParams_permute]

end EmpiricalGradientsAndAlgorithm

/-! ## Section 4: Finite-Sample Uniform Hoeffding, Support Recovery & End-to-End Generalization -/

section FiniteSampleGeneralization

/-- **Two-Sided Uniform Hoeffding Concentration for Bounded Families**:
derived directly from `StatLean.StatisticalLearning.finiteClass_measure_uniformDeviation_le`. -/
theorem uniform_hoeffding_bounded {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D]
    {n : ℕ} (models : Finset H) (g : H → Z → ℝ) {M t : ℝ}
    (hM : 0 < M) (hbound : ∀ h ∈ models, ∀ z, |g h z| ≤ M)
    (hmeas : ∀ h ∈ models, Measurable (g h))
    (hn : 1 ≤ n) (ht : 0 < t) :
    sampleLaw D n
      {s | ∃ h ∈ models, t < |(n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) - ∫ z, g h z ∂D|} ≤
      ENNReal.ofReal (2 * (models.card : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * M ^ 2))) := by
  let loss : H → Z → ℝ := fun h z => (g h z + M) / (2 * M)
  have h2M : 0 < 2 * M := by linarith
  have hrange : ∀ h ∈ models, ∀ z, loss h z ∈ Set.Icc (0 : ℝ) 1 := by
    intro h hh z
    have hab := abs_le.mp (hbound h hh z)
    refine ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
  have hmeas_loss : ∀ h ∈ models, Measurable (loss h) := fun h hh =>
    ((hmeas h hh).add measurable_const).div_const (2 * M)
  have hε : 0 < t / (2 * M) := div_pos ht h2M
  have hstat := finiteClass_measure_uniformDeviation_le
    (D := D) (ℓ := loss) models hrange hmeas_loss hn hε
  have hexp : -2 * (n : ℝ) * (t / (2 * M)) ^ 2 = -(n : ℝ) * t ^ 2 / (2 * M ^ 2) := by
    field_simp [hM.ne']
  rw [hexp] at hstat
  refine le_trans (measure_mono ?_) hstat
  intro s hs
  obtain ⟨h, hh, hdev⟩ := hs
  refine ⟨h, hh, ?_⟩
  have hint_g : Integrable (g h) D :=
    (integrable_const M).mono' (hmeas h hh).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbound h hh z)
  have hrisk : StatLean.StatisticalLearning.risk D loss h = ((∫ z, g h z ∂D) + M) / (2 * M) := by
    unfold StatLean.StatisticalLearning.risk
    dsimp only [loss]
    rw [integral_div, integral_add hint_g (integrable_const M), integral_const, probReal_univ,
      one_smul]
  have hemp : StatLean.StatisticalLearning.empRisk loss s h =
      ((n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) + M) / (2 * M) := by
    unfold StatLean.StatisticalLearning.empRisk
    dsimp only [loss]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0, hM.ne']
  rw [hemp, hrisk]
  have hdiff : ((n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) + M) / (2 * M) -
      ((∫ z, g h z ∂D) + M) / (2 * M) =
      ((n : ℝ)⁻¹ * (∑ i : Fin n, g h (s i)) - ∫ z, g h z ∂D) / (2 * M) := by
    ring
  rw [hdiff, abs_div, abs_of_pos h2M]
  exact div_lt_div_of_pos_right hdev h2M

/-- Label a finite Boolean sample `samples : Fin n → (Fin d → ZMod 2)` with target `f`. -/
def labelSamples {d n : ℕ} (f : (Fin d → ZMod 2) → ℝ)
    (samples : Fin n → Fin d → ZMod 2) : Fin n → (Fin d → ZMod 2) × ℝ :=
  fun i => (samples i, f (samples i))

/-- Convert an outer-measure tail bound `sampleLaw D n bad ≤ ofReal δ` on a finite discrete sample
space into a real probability lower bound `(sampleLaw D n).real good ≥ 1 - δ`. -/
theorem prob_good_of_tail_le {d n : ℕ} {good bad : Set (Fin n → Fin d → ZMod 2)}
    {δ : ℝ} (hδ : 0 ≤ δ) (hcompl : goodᶜ ⊆ bad)
    (htail : sampleLaw (unifCube d) n bad ≤ ENNReal.ofReal δ) :
    1 - δ ≤ (sampleLaw (unifCube d) n).real good := by
  have hmeas_good : MeasurableSet good := (Set.toFinite good).measurableSet
  have hbad_le : sampleLaw (unifCube d) n goodᶜ ≤ ENNReal.ofReal δ :=
    (measure_mono hcompl).trans htail
  have hreal_compl : (sampleLaw (unifCube d) n).real goodᶜ ≤ δ := by
    rw [MeasureTheory.measureReal_def]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le
    simpa [ENNReal.toReal_ofReal hδ] using hto
  have hsum : (sampleLaw (unifCube d) n).real goodᶜ =
      1 - (sampleLaw (unifCube d) n).real good := by
    rw [measureReal_compl hmeas_good, probReal_univ]
  linarith

/-! ### Part 4A: Raw Un-Thresholded 1-Step Empirical GD Support Separation -/

/-- **Raw 1-Step Empirical GD Support Separation** (no thresholding, no normalization):
for any bounded `k`-sparse function `f` whose linear correlations satisfy `|E[f(x) x_j]| ≥ β_min`
on `S` and `E[f(x) x_j] = 0` off `S`, one raw empirical GD step from `S`-blind zero init separates
relevant vs irrelevant coordinates with probability `≥ 1 - 2 d exp(-n t² / (2 B²))`. -/
theorem raw_oneStep_gd_support_separation {d n : ℕ} (S : Finset (Fin d))
    (f : (Fin d → ZMod 2) → ℝ) {B β_min t : ℝ}
    (hB : 0 < B) (hbound : ∀ x, |f x| ≤ B)
    (hrel : ∀ j ∈ S, β_min ≤ |cubeExpect (fun x => f x * embedBool x j)|)
    (hirrel : ∀ j ∉ S, cubeExpect (fun x => f x * embedBool x j) = 0)
    (hn : 1 ≤ n) (ht : 0 < t) :
    sampleLaw (unifCube d) n
      {samples |
        ¬ ((∀ j ∈ S, β_min - t ≤ |rawOneStepW1 (labelSamples f samples) j|) ∧
           (∀ j ∉ S, |rawOneStepW1 (labelSamples f samples) j| ≤ t))} ≤
      ENNReal.ofReal (2 * (d : ℝ) * Real.exp (-(n : ℝ) * t ^ 2 / (2 * B ^ 2))) := by
  let g : Fin d → (Fin d → ZMod 2) → ℝ := fun j x => f x * embedBool x j
  have hgbound : ∀ j ∈ (Finset.univ : Finset (Fin d)), ∀ x, |g j x| ≤ B := by
    intro j _ x
    dsimp only [g]
    rw [abs_mul, abs_embedBool, mul_one]
    exact hbound x
  have hgmeas : ∀ j ∈ (Finset.univ : Finset (Fin d)), Measurable (g j) := fun _ _ =>
    measurable_of_countable _
  have hhoeff := uniform_hoeffding_bounded (unifCube d) (Finset.univ : Finset (Fin d)) g
    hB hgbound hgmeas hn ht
  simp only [Finset.card_univ, Fintype.card_fin] at hhoeff
  refine le_trans (measure_mono ?_) hhoeff
  intro samples hbad
  by_contra hnone
  have hgood : ∀ j : Fin d,
      |(n : ℝ)⁻¹ * (∑ i : Fin n, g j (samples i)) - ∫ x, g j x ∂(unifCube d)| ≤ t := by
    intro j
    by_contra hgt
    exact hnone ⟨j, Finset.mem_univ j, lt_of_not_ge hgt⟩
  have hok : (∀ j ∈ S, β_min - t ≤ |rawOneStepW1 (labelSamples f samples) j|) ∧
      (∀ j ∉ S, |rawOneStepW1 (labelSamples f samples) j| ≤ t) := by
    constructor
    · intro j hj
      have hjg := hgood j
      rw [integral_unifCube_eq_cubeExpect] at hjg
      have hraw : rawOneStepW1 (labelSamples f samples) j =
          (n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i) := by
        rw [rawOneStepW1_eq]
        rfl
      rw [hraw]
      have htri : |cubeExpect (g j)| - |(n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i)| ≤
          |(n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i) - cubeExpect (g j)| := by
        have h := abs_sub_abs_le_abs_sub (cubeExpect (g j)) ((n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i))
        rw [abs_sub_comm] at h
        exact h
      linarith [hrel j hj]
    · intro j hj
      have hjg := hgood j
      rw [integral_unifCube_eq_cubeExpect] at hjg
      have hraw : rawOneStepW1 (labelSamples f samples) j =
          (n : ℝ)⁻¹ * ∑ i : Fin n, g j (samples i) := by
        rw [rawOneStepW1_eq]
        rfl
      rw [hraw]
      have h0 : cubeExpect (g j) = 0 := hirrel j hj
      simpa [h0] using hjg
  exact hbad hok

/-- Linear-correlated `k`-sparse parity `f(x) = ∑_{j ∈ S} β_j x_j + γ χ_S(x)` (`|S| ≥ 2`) has
exact linear correlations `β_j` on `S` and `0` outside `S`. -/
theorem correlated_parity_linear_correlation {d : ℕ} (S : Finset (Fin d)) (hS : 2 ≤ S.card)
    (β : Fin d → ℝ) (γ : ℝ) (j : Fin d) :
    cubeExpect (fun x =>
      ((∑ u ∈ S, β u * embedBool x u) + γ * walshChar S x) * embedBool x j) =
      if j ∈ S then β j else 0 := by
  have hrew : ∀ x : Fin d → ZMod 2,
      ((∑ u ∈ S, β u * embedBool x u) + γ * walshChar S x) * embedBool x j =
      (∑ u ∈ S, β u * (walshChar {u} x * walshChar {j} x)) +
        γ * (walshChar S x * walshChar {j} x) := by
    intro x
    simp_rw [walshChar_singleton, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by ring
    · ring
  simp_rw [hrew]
  rw [cubeExpect_add, cubeExpect_sum, cubeExpect_mul_const, walshChar_orthonormal]
  have hneS : S ≠ {j} := by
    intro h
    have hc := congrArg Finset.card h
    simp at hc
    omega
  rw [ite_eq_right (fun h => hneS h), mul_zero, add_zero]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro u _ huj
      have hne : ({u} : Finset (Fin d)) ≠ {j} := by
        intro h
        exact huj (Finset.singleton_injective h)
      simp [hne]
    · intro hnot
      exact absurd hj hnot
  · rw [ite_eq_right (fun h => hj h)]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hne : ({u} : Finset (Fin d)) ≠ {j} := by
      intro h
      have huj := Finset.singleton_injective h
      subst huj
      exact hj hu
    simp [hne]

/-! ### Part 4B: End-to-End `k`-Step Leap-1 Staircase Discovery & Generalization -/

/-- Deterministic induction on the Hoeffding-good event: if all `k * d` fixed stage-gradient
correlations are within `τ < α_min / 2` of their population values, then `learnedWeightsAfter`
recovers `supportWeights (prefixFinset s r)` at every stage `r ≤ k`. -/
theorem deterministic_staircase_recovery {d k n : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (samples : Fin n → Fin d → ZMod 2) {α_min τ : ℝ}
    (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hτ : 2 * τ < α_min)
    (hdev : ∀ r : Fin k, ∀ j : Fin d,
      |(n : ℝ)⁻¹ * (∑ i : Fin n,
          staircaseTarget s α (samples i) *
            deriv staircaseActFn
              (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool (samples i) u) *
            embedBool (samples i) j) -
        cubeExpect (fun x =>
          staircaseTarget s α x *
            deriv staircaseActFn
              (∑ u : Fin d, supportWeights (prefixFinset s r.val) u * embedBool x u) *
            embedBool x j)| ≤ τ) :
    ∀ r : ℕ, r ≤ k →
      learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ r =
        supportWeights (prefixFinset s r) := by
  intro r hr
  induction r with
  | zero =>
    funext j
    simp [learnedWeightsAfter, supportWeights, prefixFinset_zero]
  | succ r ih =>
    have hrk : r < k := Nat.lt_of_succ_le hr
    let rFin : Fin k := ⟨r, hrk⟩
    have hprev := ih (Nat.le_of_lt hrk)
    funext j
    change discoverStep (labelSamples (staircaseTarget s α) samples) τ
      (learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ r) j =
      supportWeights (prefixFinset s (r + 1)) j
    rw [hprev]
    unfold discoverStep
    by_cases hmem : j ∈ prefixFinset s r
    · have hne0 : supportWeights (prefixFinset s r) j ≠ 0 := by
        simp [supportWeights, hmem, ne_of_gt Real.pi_pos]
      rw [ite_eq_left hne0]
      have hmem' : j ∈ prefixFinset s (r + 1) := by
        rw [prefixFinset_succ s rFin]
        exact Finset.mem_insert_of_mem hmem
      simp [supportWeights, hmem, hmem']
    · have heq0 : ¬(supportWeights (prefixFinset s r) j ≠ 0) := by
        simp [supportWeights, hmem]
      rw [ite_eq_right (fun h => heq0 h)]
      have hgrad_eq : empGradStepCoord (labelSamples (staircaseTarget s α) samples)
          (supportWeights (prefixFinset s r)) j =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            staircaseTarget s α (samples i) *
              deriv staircaseActFn
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
              embedBool (samples i) j := by
        rw [empGradStepCoord_eq]
        rfl
      have hpop := staircase_stage_correlation_exact s α rFin j hmem
      have hdj := hdev rFin j
      rw [hgrad_eq]
      by_cases hjs : j = s rFin
      · rw [ite_eq_left hjs] at hpop
        have habspop : |cubeExpect (fun x =>
            staircaseTarget s α x *
              deriv staircaseActFn
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool x u) *
              embedBool x j)| = |α rFin| := by
          rw [hpop, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have htri : |cubeExpect (fun x =>
            staircaseTarget s α x *
              deriv staircaseActFn
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool x u) *
              embedBool x j)| -
            |(n : ℝ)⁻¹ * ∑ i : Fin n,
              staircaseTarget s α (samples i) *
                deriv staircaseActFn
                  (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
                embedBool (samples i) j| ≤ τ := by
          have h := abs_sub_abs_le_abs_sub
            (cubeExpect (fun x =>
              staircaseTarget s α x *
                deriv staircaseActFn
                  (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool x u) *
                embedBool x j))
            ((n : ℝ)⁻¹ * ∑ i : Fin n,
              staircaseTarget s α (samples i) *
                deriv staircaseActFn
                  (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
                embedBool (samples i) j)
          rw [abs_sub_comm] at h
          exact h.trans hdj
        have hgt : τ < |(n : ℝ)⁻¹ * ∑ i : Fin n,
            staircaseTarget s α (samples i) *
              deriv staircaseActFn
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
              embedBool (samples i) j| := by
          linarith [hα rFin, habspop]
        rw [ite_eq_left hgt]
        have hmem' : j ∈ prefixFinset s (r + 1) := by
          rw [prefixFinset_succ s rFin, hjs]
          exact Finset.mem_insert_self _ _
        simp [supportWeights, hmem']
      · rw [ite_eq_right (fun h => hjs h)] at hpop
        have hle : |(n : ℝ)⁻¹ * ∑ i : Fin n,
            staircaseTarget s α (samples i) *
              deriv staircaseActFn
                (∑ u : Fin d, supportWeights (prefixFinset s r) u * embedBool (samples i) u) *
              embedBool (samples i) j| ≤ τ := by
          simpa [hpop] using hdj
        rw [ite_eq_right (fun h => not_lt_of_ge hle h)]
        have hnotmem' : j ∉ prefixFinset s (r + 1) := by
          rw [prefixFinset_succ s rFin, Finset.mem_insert, not_or]
          exact ⟨hjs, hmem⟩
        simp [supportWeights, hnotmem']

/-- Exact pointwise residual expansion of `trainedStaircaseParams` once the learned first-layer
rows equal `supportWeights (prefixFinset s (r + 1))`. -/
theorem trainedStaircaseParams_diff_eq {d k n : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ)
    (hW1 : ∀ r : Fin k, learnedW1 k D τ r = supportWeights (prefixFinset s (r.val + 1)))
    (x : Fin d → ZMod 2) :
    (trainedStaircaseParams k D τ).forward staircaseActFn (embedBool x) - staircaseTarget s α x =
      ∑ r : Fin k,
        ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * learnedW2 k D τ r - α r) *
          walshChar (prefixFinset s (r.val + 1)) x := by
  unfold SmoothTwoLayerParams.forward twoLayerForward trainedStaircaseParams staircaseTarget
    preactivation
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hW1 r, staircaseActFn_val_supportWeights, card_prefixFinset s (Nat.succ_le_of_lt r.isLt)]
  ring

/-- Exact Parseval MSE identity for `trainedStaircaseParams` once the learned first-layer rows
equal `supportWeights (prefixFinset s (r + 1))`. -/
theorem trainedStaircaseParams_exact_cubeMSE {d k n : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (τ : ℝ)
    (hW1 : ∀ r : Fin k, learnedW1 k D τ r = supportWeights (prefixFinset s (r.val + 1))) :
    cubeMSE (fun x => (trainedStaircaseParams k D τ).forward staircaseActFn (embedBool x))
        (staircaseTarget s α) =
      ∑ r : Fin k,
        ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * learnedW2 k D τ r - α r) ^ 2 := by
  let c : Fin k → ℝ := fun r => (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * learnedW2 k D τ r - α r
  have hdiff : ∀ x : Fin d → ZMod 2,
      (trainedStaircaseParams k D τ).forward staircaseActFn (embedBool x) - staircaseTarget s α x =
        ∑ r : Fin k, c r * walshChar (prefixFinset s (r.val + 1)) x := fun x =>
    trainedStaircaseParams_diff_eq s α D τ hW1 x
  unfold cubeMSE
  simp_rw [hdiff]
  have hsq : ∀ x : Fin d → ZMod 2,
      (∑ r : Fin k, c r * walshChar (prefixFinset s (r.val + 1)) x) ^ 2 =
        ∑ r : Fin k, ∑ m : Fin k,
          (c r * c m) * (walshChar (prefixFinset s (r.val + 1)) x *
            walshChar (prefixFinset s (m.val + 1)) x) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hsq]
  rw [cubeExpect_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cubeExpect_sum]
  simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
  rw [Finset.sum_eq_single r]
  · simp only [ite_true, mul_one, c, sq]
  · intro m _ hm
    have hne : prefixFinset s (r.val + 1) ≠ prefixFinset s (m.val + 1) :=
      fun h => hm (prefixFinset_injective s h).symm
    simp [hne]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- **End-to-End `S`-Blind Finite-Sample Feature-Learning Tail Theorem**:
on a single IID sample of size `n ≥ 1` from `unifCube d`, `trainedStaircaseParams` simultaneously
achieves exact ordered feature recovery, exact support recovery, population excess MSE `≤ k * η_ro²`,
uniform pointwise error `≤ k * η_ro` across all `2^d` inputs, and exact recovery of pure `k`-parity
`χ_S` at the top neuron, outside `2 k d exp(-n τ² / (2 B_f²)) + 2 k exp(-n η_ro² / (2 B_f²))`. -/
theorem staircase_end_to_end_feature_learning_tail {d k n : ℕ} (hk : 1 ≤ k)
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min τ η_ro : ℝ}
    (hBf : 0 < B_f) (hbound : ∀ x, |staircaseTarget s α x| ≤ B_f)
    (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hn : 1 ≤ n) (hτ_pos : 0 < τ) (hτ : 2 * τ < α_min) (hη : 0 < η_ro) :
    sampleLaw (unifCube d) n
      {samples |
        ¬ ((∀ r : Fin k,
              learnedW1 k (labelSamples (staircaseTarget s α) samples) τ r =
                supportWeights (prefixFinset s (r.val + 1))) ∧
           (∀ j : Fin d,
              j ∈ staircaseSupport s ↔
                learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2) ∧
           (cubeMSE
              (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
                staircaseActFn (embedBool x))
              (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2) ∧
           (∀ x : Fin d → ZMod 2,
              |(trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
                staircaseActFn (embedBool x) - staircaseTarget s α x| ≤ (k : ℝ) * η_ro) ∧
           (∀ x : Fin d → ZMod 2,
              (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
                staircaseActFn (preactivation
                  (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).W₁
                  (embedBool x) ⟨k - 1, by omega⟩) =
                walshChar (staircaseSupport s) x))} ≤
      ENNReal.ofReal
        (2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) +
         2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))) := by
  let gStage : Fin k × Fin d → (Fin d → ZMod 2) → ℝ := fun p x =>
    staircaseTarget s α x *
      deriv staircaseActFn (∑ u : Fin d, supportWeights (prefixFinset s p.1.val) u * embedBool x u) *
      embedBool x p.2
  let gRead : Fin k → (Fin d → ZMod 2) → ℝ := fun r x =>
    staircaseTarget s α x *
      staircaseActFn (∑ u : Fin d, supportWeights (prefixFinset s (r.val + 1)) u * embedBool x u)
  have hgStage_bound : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin d)), ∀ x, |gStage p x| ≤ B_f := by
    intro p _ x
    dsimp only [gStage]
    rw [staircaseActFn_deriv_supportWeights, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_walshChar, abs_embedBool, mul_one, mul_one]
    exact hbound x
  have hgRead_bound : ∀ r ∈ (Finset.univ : Finset (Fin k)), ∀ x, |gRead r x| ≤ B_f := by
    intro r _ x
    dsimp only [gRead]
    rw [staircaseActFn_val_supportWeights, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_walshChar, mul_one]
    exact hbound x
  have htail1 := uniform_hoeffding_bounded (unifCube d) (Finset.univ : Finset (Fin k × Fin d))
    gStage hBf hgStage_bound (fun _ _ => measurable_of_countable _) hn hτ_pos
  have htail2 := uniform_hoeffding_bounded (unifCube d) (Finset.univ : Finset (Fin k))
    gRead hBf hgRead_bound (fun _ _ => measurable_of_countable _) hn hη
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htail1 htail2
  let E1 : Set (Fin n → Fin d → ZMod 2) :=
    {samples | ∃ p ∈ (Finset.univ : Finset (Fin k × Fin d)),
      τ < |(n : ℝ)⁻¹ * (∑ i : Fin n, gStage p (samples i)) - ∫ x, gStage p x ∂(unifCube d)|}
  let E2 : Set (Fin n → Fin d → ZMod 2) :=
    {samples | ∃ r ∈ (Finset.univ : Finset (Fin k)),
      η_ro < |(n : ℝ)⁻¹ * (∑ i : Fin n, gRead r (samples i)) - ∫ x, gRead r x ∂(unifCube d)|}
  have hsub : {samples |
        ¬ ((∀ r : Fin k,
              learnedW1 k (labelSamples (staircaseTarget s α) samples) τ r =
                supportWeights (prefixFinset s (r.val + 1))) ∧
           (∀ j : Fin d,
              j ∈ staircaseSupport s ↔
                learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2) ∧
           (cubeMSE
              (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
                staircaseActFn (embedBool x))
              (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2) ∧
           (∀ x : Fin d → ZMod 2,
              |(trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
                staircaseActFn (embedBool x) - staircaseTarget s α x| ≤ (k : ℝ) * η_ro) ∧
           (∀ x : Fin d → ZMod 2,
              (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
                staircaseActFn (preactivation
                  (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).W₁
                  (embedBool x) ⟨k - 1, by omega⟩) =
                walshChar (staircaseSupport s) x))} ⊆ E1 ∪ E2 := by
    intro samples hbad
    by_contra hnot
    have hnot1 : samples ∉ E1 := fun h => hnot (Or.inl h)
    have hnot2 : samples ∉ E2 := fun h => hnot (Or.inr h)
    have hdev1 : ∀ r : Fin k, ∀ j : Fin d,
        |(n : ℝ)⁻¹ * (∑ i : Fin n, gStage (r, j) (samples i)) - cubeExpect (gStage (r, j))| ≤ τ := by
      intro r j
      rw [← integral_unifCube_eq_cubeExpect]
      by_contra hgt
      exact hnot1 ⟨(r, j), Finset.mem_univ _, lt_of_not_ge hgt⟩
    have hdev2 : ∀ r : Fin k,
        |(n : ℝ)⁻¹ * (∑ i : Fin n, gRead r (samples i)) - cubeExpect (gRead r)| ≤ η_ro := by
      intro r
      rw [← integral_unifCube_eq_cubeExpect]
      by_contra hgt
      exact hnot2 ⟨r, Finset.mem_univ _, lt_of_not_ge hgt⟩
    have hrec := deterministic_staircase_recovery s α samples hα hτ hdev1
    have hW1 : ∀ r : Fin k,
        learnedW1 k (labelSamples (staircaseTarget s α) samples) τ r =
          supportWeights (prefixFinset s (r.val + 1)) := by
      intro r
      funext j
      exact congrFun (hrec (r.val + 1) (Nat.succ_le_of_lt r.isLt)) j
    have hsupp : ∀ j : Fin d,
        j ∈ staircaseSupport s ↔
          learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2 := by
      intro j
      rw [hrec k le_rfl, prefixFinset_full s]
      unfold supportWeights
      by_cases hj : j ∈ staircaseSupport s
      · simp [hj]
      · simp [hj, ne_of_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2))]
    have hcoef : ∀ r : Fin k,
        |(-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
            learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r| ≤ η_ro := by
      intro r
      have hr2 := hdev2 r
      have hpop_r : cubeExpect (gRead r) = (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r :=
        staircase_readout_correlation_exact s α r
      have hemp_r : learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r =
          (n : ℝ)⁻¹ * ∑ i : Fin n, gRead r (samples i) := by
        rw [learnedW2_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [labelSamples, hW1 r, gRead]
      rw [hpop_r, ← hemp_r] at hr2
      have hsign_sq : ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hrewrite :
          (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r =
            (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              (learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r -
                (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r) := by
        calc
          (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r
              = (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                  learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r -
                  (((-1 : ℝ) ^ ((r.val + 2) / 2 + 1)) ^ 2) * α r := by rw [hsign_sq, one_mul]
          _ = (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                (learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r -
                  (-1 : ℝ) ^ ((r.val + 2) / 2 + 1) * α r) := by ring
      rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hr2
    have hmse : cubeMSE
        (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
          staircaseActFn (embedBool x))
        (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2 := by
      rw [trainedStaircaseParams_exact_cubeMSE s α _ τ hW1]
      calc
        ∑ r : Fin k,
            ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r) ^ 2
            ≤ ∑ _r : Fin k, η_ro ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r), hcoef r])
                (hcoef r)
        _ = (k : ℝ) * η_ro ^ 2 := by simp
    have hpt : ∀ x : Fin d → ZMod 2,
        |(trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
          staircaseActFn (embedBool x) - staircaseTarget s α x| ≤ (k : ℝ) * η_ro := by
      intro x
      rw [trainedStaircaseParams_diff_eq s α _ τ hW1 x]
      calc
        |∑ r : Fin k,
            ((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
              learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r) *
              walshChar (prefixFinset s (r.val + 1)) x|
            ≤ ∑ r : Fin k,
                |((-1 : ℝ) ^ ((r.val + 2) / 2 + 1) *
                  learnedW2 k (labelSamples (staircaseTarget s α) samples) τ r - α r) *
                  walshChar (prefixFinset s (r.val + 1)) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin k, η_ro := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_walshChar, mul_one]
              exact hcoef r
        _ = (k : ℝ) * η_ro := by simp
    have htop : ∀ x : Fin d → ZMod 2,
        (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
          staircaseActFn (preactivation
            (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).W₁
            (embedBool x) ⟨k - 1, by omega⟩) =
          walshChar (staircaseSupport s) x := by
      intro x
      have hk1 : k - 1 + 1 = k := by omega
      change (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
          staircaseActFn (∑ u : Fin d,
            learnedW1 k (labelSamples (staircaseTarget s α) samples) τ ⟨k - 1, by omega⟩ u *
              embedBool x u) = _
      rw [hW1 ⟨k - 1, by omega⟩]
      dsimp only
      rw [hk1, prefixFinset_full s, staircaseActFn_val_supportWeights, card_staircaseSupport s]
      have hsq1 : ((-1 : ℝ) ^ ((k + 1) / 2 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        (-1 : ℝ) ^ ((k + 1) / 2 + 1) *
            ((-1 : ℝ) ^ ((k + 1) / 2 + 1) * walshChar (staircaseSupport s) x)
            = ((-1 : ℝ) ^ ((k + 1) / 2 + 1)) ^ 2 * walshChar (staircaseSupport s) x := by ring
        _ = walshChar (staircaseSupport s) x := by rw [hsq1, one_mul]
    exact hbad ⟨hW1, hsupp, hmse, hpt, htop⟩
  have hnonneg1 : 0 ≤ 2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) := by
    positivity
  have hnonneg2 : 0 ≤ 2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2)) := by
    positivity
  calc
    sampleLaw (unifCube d) n _
        ≤ sampleLaw (unifCube d) n (E1 ∪ E2) := measure_mono hsub
    _ ≤ sampleLaw (unifCube d) n E1 + sampleLaw (unifCube d) n E2 := measure_union_le E1 E2
    _ ≤ ENNReal.ofReal (2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2))) +
          ENNReal.ofReal (2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))) :=
        add_le_add htail1 htail2
    _ = ENNReal.ofReal
          (2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) +
           2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))) :=
        (ENNReal.ofReal_add hnonneg1 hnonneg2).symm

/-- If `|f x - g x| < γ₀ ≤ |g x|` everywhere on `{±1}^d`, then `f` and `g` have identical signs
on all `2^d` inputs and exact `popZeroOneRisk f g = 0`. -/
theorem popZeroOneRisk_eq_zero_of_margin {d : ℕ} {f g : (Fin d → ZMod 2) → ℝ} {γ₀ : ℝ}
    (hmargin : ∀ x, γ₀ ≤ |g x|) (herr : ∀ x, |f x - g x| < γ₀) :
    popZeroOneRisk f g = 0 := by
  unfold popZeroOneRisk cubeExpect
  have hzero : ∀ x : Fin d → ZMod 2, (if (0 ≤ f x ↔ 0 ≤ g x) then (0 : ℝ) else 1) = 0 := by
    intro x
    have hiff : 0 ≤ f x ↔ 0 ≤ g x := by
      have hm := hmargin x
      have he := abs_lt.mp (herr x)
      rcases le_or_gt 0 (g x) with hg | hg
      · rw [abs_of_nonneg hg] at hm
        exact ⟨fun _ => hg, fun _ => by linarith⟩
      · rw [abs_of_neg hg] at hm
        exact ⟨fun hf => absurd (by linarith : f x < 0) (not_lt_of_ge hf),
          fun h => absurd h (not_le_of_gt hg)⟩
    rw [ite_eq_left hiff]
  simp [hzero]

/-- **End-to-End High-Probability Generalization Theorem (MSE + Exact 0-1 Zero Risk)**. -/
theorem staircase_end_to_end_generalization_prob {d k n : ℕ} (hk : 1 ≤ k)
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min τ η_ro γ₀ δ : ℝ}
    (hBf : 0 < B_f) (hbound : ∀ x, |staircaseTarget s α x| ≤ B_f)
    (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hmargin : ∀ x, γ₀ ≤ |staircaseTarget s α x|)
    (hn : 1 ≤ n) (hτ_pos : 0 < τ) (hτ : 2 * τ < α_min) (hη : 0 < η_ro)
    (hγ : (k : ℝ) * η_ro < γ₀)
    (hδ_pos : 0 ≤ δ)
    (hδ : 2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) +
          2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2)) ≤ δ) :
    1 - δ ≤
      (sampleLaw (unifCube d) n).real
        {samples |
          (∀ j : Fin d,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) τ k j = Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s α) ≤ (k : ℝ) * η_ro ^ 2) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s α) = 0)} := by
  have htail := staircase_end_to_end_feature_learning_tail hk s α hBf hbound hα hn hτ_pos hτ hη
  have htail' : sampleLaw (unifCube d) n _ ≤ ENNReal.ofReal δ :=
    htail.trans (ENNReal.ofReal_le_ofReal hδ)
  refine prob_good_of_tail_le hδ_pos ?_ htail'
  intro samples hnot hgood
  obtain ⟨_, hsupp, hmse, hpt, _⟩ := hgood
  have h01 : popZeroOneRisk
      (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) τ).forward
        staircaseActFn (embedBool x))
      (staircaseTarget s α) = 0 :=
    popZeroOneRisk_eq_zero_of_margin hmargin fun x => (hpt x).trans_lt hγ
  exact hnot ⟨hsupp, hmse, h01⟩

/-- **Explicit Sample-Complexity Generalization Bound
`n = O((B_f²/α_min²) log(kd/δ) + (k B_f²/ε) log(k/δ))`**, completely independent of `2^d`. -/
theorem staircase_sample_complexity_generalization {d k n : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) {B_f α_min ε δ : ℝ}
    (hBf : 0 < B_f) (hbound : ∀ x, |staircaseTarget s α x| ≤ B_f)
    (hα_pos : 0 < α_min) (hα : ∀ r : Fin k, α_min ≤ |α r|)
    (hε : 0 < ε) (hδ : 0 < δ) (hn : 1 ≤ n)
    (hn1 : 18 * B_f ^ 2 / α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / δ) ≤ (n : ℝ))
    (hn2 : 2 * (k : ℝ) * B_f ^ 2 / ε * Real.log (4 * (k : ℝ) / δ) ≤ (n : ℝ)) :
    1 - δ ≤
      (sampleLaw (unifCube d) n).real
        {samples |
          (∀ j : Fin d,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s α) samples) (α_min / 3) k j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget s α) samples) (α_min / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s α) ≤ ε)} := by
  let τ : ℝ := α_min / 3
  let η_ro : ℝ := Real.sqrt (ε / (k : ℝ))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hkd_pos : (0 : ℝ) < ((k * d : ℕ) : ℝ) := by
    push_cast
    exact mul_pos hk_pos hd_pos
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ : 2 * τ < α_min := by dsimp [τ]; linarith
  have hη_pos : 0 < η_ro := Real.sqrt_pos.mpr (div_pos hε hk_pos)
  have hη_sq : η_ro ^ 2 = ε / (k : ℝ) := Real.sq_sqrt (div_pos hε hk_pos).le
  have hkη : (k : ℝ) * η_ro ^ 2 = ε := by
    rw [hη_sq]
    field_simp [hk_pos.ne']
  have hterm1 : 2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2)) ≤ δ / 2 := by
    have hcoeff : 0 < 2 * ((k * d : ℕ) : ℝ) := by positivity
    have hexp_le : -(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2) ≤ -Real.log (4 * ((k * d : ℕ) : ℝ) / δ) := by
      have hrate : τ ^ 2 / (2 * B_f ^ 2) = α_min ^ 2 / (18 * B_f ^ 2) := by
        dsimp [τ]
        field_simp [hBf.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hn1
        (div_nonneg (sq_nonneg α_min) (by positivity : (0 : ℝ) ≤ 18 * B_f ^ 2))
      have hsimp : α_min ^ 2 / (18 * B_f ^ 2) *
          (18 * B_f ^ 2 / α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / δ)) =
          Real.log (4 * ((k * d : ℕ) : ℝ) / δ) := by
        field_simp [hBf.ne', hα_pos.ne']
      rw [hsimp] at hmul
      have hlhs : -(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2) = -(α_min ^ 2 / (18 * B_f ^ 2) * (n : ℝ)) := by
        rw [← hrate]
        ring
      linarith
    calc
      2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * τ ^ 2 / (2 * B_f ^ 2))
          ≤ 2 * ((k * d : ℕ) : ℝ) * Real.exp (-Real.log (4 * ((k * d : ℕ) : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hcoeff.le
      _ = 2 * ((k * d : ℕ) : ℝ) * (4 * ((k * d : ℕ) : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
            field_simp [hkd_pos.ne', hδ.ne']
            ring
  have hterm2 : 2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2)) ≤ δ / 2 := by
    have hcoeff : 0 < 2 * (k : ℝ) := by positivity
    have hexp_le : -(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2) ≤ -Real.log (4 * (k : ℝ) / δ) := by
      have hrate : η_ro ^ 2 / (2 * B_f ^ 2) = ε / (2 * (k : ℝ) * B_f ^ 2) := by
        rw [hη_sq]
        field_simp [hk_pos.ne', hBf.ne']
      have hmul := mul_le_mul_of_nonneg_left hn2
        (div_nonneg hε.le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) * B_f ^ 2))
      have hsimp : ε / (2 * (k : ℝ) * B_f ^ 2) *
          (2 * (k : ℝ) * B_f ^ 2 / ε * Real.log (4 * (k : ℝ) / δ)) =
          Real.log (4 * (k : ℝ) / δ) := by
        field_simp [hBf.ne', hk_pos.ne', hε.ne']
      rw [hsimp] at hmul
      have hlhs : -(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2) = -(ε / (2 * (k : ℝ) * B_f ^ 2) * (n : ℝ)) := by
        rw [← hrate]
        ring
      linarith
    calc
      2 * (k : ℝ) * Real.exp (-(n : ℝ) * η_ro ^ 2 / (2 * B_f ^ 2))
          ≤ 2 * (k : ℝ) * Real.exp (-Real.log (4 * (k : ℝ) / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hcoeff.le
      _ = 2 * (k : ℝ) * (4 * (k : ℝ) / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by
            field_simp [hk_pos.ne', hδ.ne']
            ring
  have htail := staircase_end_to_end_feature_learning_tail hk s α hBf hbound hα hn hτ_pos hτ hη_pos
  have htail' : sampleLaw (unifCube d) n _ ≤ ENNReal.ofReal δ :=
    htail.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine prob_good_of_tail_le hδ.le ?_ htail'
  intro samples hnot hgood
  obtain ⟨_, hsupp, hmse, _, _⟩ := hgood
  rw [hkη] at hmse
  exact hnot ⟨hsupp, hmse⟩

end FiniteSampleGeneralization

/-! ## Section 5: Deduplicated Matching Lower Bounds (Additive, Fixed-Feature, CSQ) -/

section MatchingLowerBounds

variable {d : ℕ}

/-- **Additive / Linear Model MSE Lower Bound on Leap-1 Staircase**:
reuses `Foundations.Analysis.BooleanFourier.additive_model_orth_walsh_ge_two` directly. -/
theorem additive_model_staircase_mse_lower_bound {k : ℕ}
    (s : Fin k ↪ Fin d) (α : Fin k → ℝ) (b : ℝ) (g : Fin d → ZMod 2 → ℝ) :
    (∑ r : Fin k, if 1 ≤ r.val then (α r) ^ 2 else 0) ≤
      cubeMSE (fun x => b + ∑ j : Fin d, g j (x j)) (staircaseTarget s α) := by
  let hLow : (Fin d → ZMod 2) → ℝ := fun x =>
    (b + ∑ j : Fin d, g j (x j)) -
      ∑ r : Fin k, if r.val = 0 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0
  let hHigh : (Fin d → ZMod 2) → ℝ := fun x =>
    ∑ r : Fin k, if 1 ≤ r.val then α r * walshChar (prefixFinset s (r.val + 1)) x else 0
  have hsplit : ∀ x : Fin d → ZMod 2,
      (b + ∑ j : Fin d, g j (x j)) - staircaseTarget s α x = hLow x - hHigh x := by
    intro x
    dsimp only [hLow, hHigh, staircaseTarget]
    have hsum : (∑ r : Fin k, α r * walshChar (prefixFinset s (r.val + 1)) x) =
        (∑ r : Fin k, if r.val = 0 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) +
        (∑ r : Fin k, if 1 ≤ r.val then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h0 : r.val = 0
      · simp [h0]
      · have h1 : 1 ≤ r.val := by omega
        simp [h0, h1]
    linarith
  have horth : cubeExpect (fun x => hLow x * hHigh x) = 0 := by
    have hrew : ∀ x : Fin d → ZMod 2,
        hLow x * hHigh x =
          ∑ r : Fin k,
            if 1 ≤ r.val then
              α r * ((b + ∑ j : Fin d, g j (x j)) * walshChar (prefixFinset s (r.val + 1)) x) -
              ∑ m : Fin k,
                if m.val = 0 then
                  (α m * α r) * (walshChar (prefixFinset s (m.val + 1)) x *
                    walshChar (prefixFinset s (r.val + 1)) x)
                else 0
            else 0 := by
      intro x
      dsimp only [hLow, hHigh]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 1 ≤ r.val
      · simp only [hr, ite_true, sub_mul, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : m.val = 0
          · simp only [hm, ite_true]; ring
          · simp [hm]
      · simp [hr]
    simp_rw [hrew]
    rw [cubeExpect_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : 1 ≤ r.val
    · simp only [hr, ite_true]
      rw [cubeExpect_sub, cubeExpect_mul_const, cubeExpect_sum]
      have hcard : 2 ≤ (prefixFinset s (r.val + 1)).card := by
        rw [card_prefixFinset s (Nat.succ_le_of_lt r.isLt)]
        omega
      rw [additive_model_orth_walsh_ge_two _ hcard b g, mul_zero, zero_sub]
      have h2 : (∑ m : Fin k, cubeExpect (fun x =>
          if m.val = 0 then
            (α m * α r) * (walshChar (prefixFinset s (m.val + 1)) x *
              walshChar (prefixFinset s (r.val + 1)) x)
          else 0)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m.val = 0
        · have hne : prefixFinset s (m.val + 1) ≠ prefixFinset s (r.val + 1) := by
            intro h
            have hmr := prefixFinset_injective s h
            have : m.val = r.val := congrArg Fin.val hmr
            omega
          simp only [hm, ite_true]
          rw [cubeExpect_mul_const, walshChar_orthonormal]
          have hne' : prefixFinset s (0 + 1) ≠ prefixFinset s (r.val + 1) := by
            simpa [hm] using hne
          rw [ite_eq_right (fun h => hne' h), mul_zero]
        · simp [hm, cubeExpect_const]
      rw [h2, neg_zero]
    · simp [hr, cubeExpect_const]
  have hHighSq : cubeExpect (fun x => hHigh x ^ 2) =
      ∑ r : Fin k, if 1 ≤ r.val then (α r) ^ 2 else 0 := by
    have hsq : ∀ x : Fin d → ZMod 2,
        hHigh x ^ 2 = ∑ r : Fin k, ∑ m : Fin k,
          ((if 1 ≤ r.val then α r else 0) * (if 1 ≤ m.val then α m else 0)) *
            (walshChar (prefixFinset s (r.val + 1)) x *
              walshChar (prefixFinset s (m.val + 1)) x) := by
      intro x
      have hh : hHigh x = ∑ r : Fin k, (if 1 ≤ r.val then α r else 0) *
          walshChar (prefixFinset s (r.val + 1)) x := by
        dsimp only [hHigh]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [hh, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hsq]
    rw [cubeExpect_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [cubeExpect_sum]
    simp_rw [cubeExpect_mul_const, walshChar_orthonormal]
    rw [Finset.sum_eq_single r]
    · by_cases hr : 1 ≤ r.val
      · simp [hr, sq]
      · simp [hr]
    · intro m _ hm
      have hne : prefixFinset s (r.val + 1) ≠ prefixFinset s (m.val + 1) :=
        fun h => hm (prefixFinset_injective s h).symm
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  have hpyth : cubeMSE (fun x => b + ∑ j : Fin d, g j (x j)) (staircaseTarget s α) =
      cubeExpect (fun x => hLow x ^ 2) + cubeExpect (fun x => hHigh x ^ 2) := by
    unfold cubeMSE
    simp_rw [hsplit]
    have hsubsq : ∀ x, (hLow x - hHigh x) ^ 2 =
        hLow x ^ 2 - 2 * (hLow x * hHigh x) + hHigh x ^ 2 := fun x => by ring
    simp_rw [hsubsq]
    rw [cubeExpect_add, cubeExpect_sub, cubeExpect_mul_const, horth]
    ring
  have hnn : 0 ≤ cubeExpect (fun x => hLow x ^ 2) := cubeExpect_nonneg fun _ => sq_nonneg _
  rw [hpyth, hHighSq]
  linarith

/-- **Fixed-Feature / Lazy-Kernel Average MSE Lower Bound (`1 - M / C(d, k)`)**:
direct delegation to `Theorems.Limits.CSQAndFixedFeature.walsh_fixed_feature_avg_mse_lower_bound`. -/
theorem fixed_feature_parity_avg_mse_lower_bound {M k : ℕ} (hk : k ≤ d)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ) (W : Finset (Fin d) → Fin M → ℝ) :
    1 - (M : ℝ) / (d.choose k : ℝ) ≤
      (d.choose k : ℝ)⁻¹ *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
          cubeMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) :=
  walsh_fixed_feature_avg_mse_lower_bound hk Φ W

/-- **Fixed-Feature / Lazy-Kernel Worst-Case MSE Lower Bound (`1 - M / C(d, k)`)**:
direct delegation to `Theorems.Limits.CSQAndFixedFeature.walsh_fixed_feature_exists_hard`. -/
theorem fixed_feature_parity_worstCase_mse_lower_bound {M k : ℕ} (hk : k ≤ d)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ) (W : Finset (Fin d) → Fin M → ℝ) :
    ∃ S : Finset (Fin d), S.card = k ∧
      1 - (M : ℝ) / (d.choose k : ℝ) ≤
        cubeMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) := by
  obtain ⟨S, hScard, hhard⟩ := walsh_fixed_feature_exists_hard hk Φ
  have hS_lb : 1 - (M : ℝ) / (d.choose k : ℝ) ≤
      cubeMSE (fun x => ∑ j : Fin M, W S j * Φ x j) (walshChar S) :=
    hhard (W S)
  refine ⟨S, hScard, hS_lb⟩

/-- Helper lemma: orthogonal Walsh degree-`k` projection lifts any degree-`k` pure-parity
fixed-feature lower bound directly to a worst-case leap-1 staircase lower bound
`(α (k - 1))² * (1 - M / C(d, k))`. -/
private theorem staircase_mse_ge_of_proj_parity_lb {M k : ℕ}
    (hk1 : 1 ≤ k) (α : Fin k → ℝ)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ)
    (W : (Fin k ↪ Fin d) → Fin M → ℝ)
    (S : Finset (Fin d)) (hScard : S.card = k)
    (hpar : ∀ weights : Fin M → ℝ,
      1 - (M : ℝ) / (d.choose k : ℝ) ≤
        cubeMSE (fun x => ∑ j : Fin M, weights j * walshDegProj k (fun z => Φ z j) x) (walshChar S)) :
    ∃ s : Fin k ↪ Fin d,
      (α ⟨k - 1, by omega⟩) ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
        cubeMSE (fun x => ∑ j : Fin M, W s j * Φ x j) (staircaseTarget s α) := by
  let αTop : ℝ := α ⟨k - 1, by omega⟩
  let s : Fin k ↪ Fin d := (S.orderEmbOfFin hScard).toEmbedding
  by_cases hα0 : αTop = 0
  · refine ⟨s, ?_⟩
    rw [show α ⟨k - 1, by omega⟩ = αTop from rfl, hα0, zero_pow (by norm_num), zero_mul]
    exact cubeMSE_nonneg _ _
  · let Ψ : (Fin d → ZMod 2) → Fin M → ℝ := fun x j => walshDegProj k (fun z => Φ z j) x
    have hsupp : staircaseSupport s = S := by
      ext j
      simp only [staircaseSupport, Finset.mem_image, Finset.mem_univ, true_and, s]
      constructor
      · rintro ⟨t, rfl⟩
        exact Finset.orderEmbOfFin_mem S hScard t
      · intro hj
        have hrange := Finset.range_orderEmbOfFin S hScard
        have hjmem : j ∈ Set.range (S.orderEmbOfFin hScard) := by
          rw [hrange]
          exact hj
        exact hjmem
    refine ⟨s, ?_⟩
    let h : (Fin d → ZMod 2) → ℝ := fun x => ∑ j : Fin M, W s j * Φ x j
    let h_k : (Fin d → ZMod 2) → ℝ := fun x => ∑ j : Fin M, W s j * Ψ x j
    let g_low : (Fin d → ZMod 2) → ℝ := fun x =>
      ∑ r : Fin k, if r.val < k - 1 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0
    have htarget : ∀ x, staircaseTarget s α x = g_low x + αTop * walshChar S x := by
      intro x
      unfold staircaseTarget
      dsimp only [g_low, αTop]
      have htop_r : prefixFinset s ((k - 1) + 1) = S := by
        rw [show k - 1 + 1 = k by omega, prefixFinset_full s, hsupp]
      have hsplit : (∑ r : Fin k, α r * walshChar (prefixFinset s (r.val + 1)) x) =
          (∑ r : Fin k, if r.val < k - 1 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) +
          (∑ r : Fin k, if r.val = k - 1 then α r * walshChar (prefixFinset s (r.val + 1)) x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hlt : r.val < k - 1
        · have hne : r.val ≠ k - 1 := by omega
          simp [hlt, hne]
        · have heq : r.val = k - 1 := by omega
          simp [heq]
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [htop_r]
      · intro r _ hr
        have hne : r.val ≠ k - 1 := fun h => hr (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hhk_proj : ∀ x, h_k x = walshDegProj k h x := by
      intro x
      dsimp only [h_k, Ψ, walshDegProj, h]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hce : cubeExpect (fun z => (∑ j : Fin M, W s j * Φ z j) * walshChar T z) =
          ∑ j : Fin M, W s j * cubeExpect (fun z => Φ z j * walshChar T z) := by
        have h1 : ∀ z, (∑ j : Fin M, W s j * Φ z j) * walshChar T z =
            ∑ j : Fin M, W s j * (Φ z j * walshChar T z) := fun z => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [cubeExpect_sum]
        refine Finset.sum_congr rfl fun j _ => cubeExpect_mul_const _ _
      rw [hce, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have horth : cubeExpect (fun x => ((h x - h_k x) - g_low x) * (h_k x - αTop * walshChar S x)) = 0 := by
      have h1 : cubeExpect (fun x => (h x - h_k x) * h_k x) = 0 := by
        have hmul : ∀ x, (h x - h_k x) * h_k x =
            ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
              cubeExpect (fun z => h z * walshChar T z) * ((h x - walshDegProj k h x) * walshChar T x) := by
          intro x
          rw [hhk_proj x]
          conv_lhs => rhs; unfold walshDegProj
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
        simp_rw [hmul]
        rw [cubeExpect_sum]
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [cubeExpect_mul_const, walshDegProj_orth_residual k h (Finset.mem_powersetCard.mp hT).2,
          mul_zero]
      have h2 : cubeExpect (fun x => (h x - h_k x) * (αTop * walshChar S x)) = 0 := by
        have hmul : ∀ x, (h x - h_k x) * (αTop * walshChar S x) =
            αTop * ((h x - walshDegProj k h x) * walshChar S x) := fun x => by
          rw [hhk_proj]; ring
        simp_rw [hmul]
        rw [cubeExpect_mul_const, walshDegProj_orth_residual k h hScard, mul_zero]
      have h3 : cubeExpect (fun x => g_low x * h_k x) = 0 := by
        simp_rw [hhk_proj]
        have hmul : ∀ x, g_low x * walshDegProj k h x =
            ∑ r : Fin k, if r.val < k - 1 then
              α r * (walshDegProj k h x * walshChar (prefixFinset s (r.val + 1)) x)
            else 0 := by
          intro x
          dsimp only [g_low]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
        simp_rw [hmul]
        rw [cubeExpect_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hlt : r.val < k - 1
        · simp only [hlt, ite_true]
          rw [cubeExpect_mul_const, walshDegProj_orth_lower_walsh k h]
          · simp
          · rw [card_prefixFinset s (Nat.succ_le_of_lt r.isLt)]; omega
        · simp [hlt, cubeExpect_const]
      have h4 : cubeExpect (fun x => g_low x * (αTop * walshChar S x)) = 0 := by
        have hmul : ∀ x, g_low x * (αTop * walshChar S x) =
            ∑ r : Fin k, if r.val < k - 1 then
              (α r * αTop) * (walshChar (prefixFinset s (r.val + 1)) x * walshChar S x)
            else 0 := by
          intro x
          dsimp only [g_low]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
        simp_rw [hmul]
        rw [cubeExpect_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hlt : r.val < k - 1
        · simp only [hlt, ite_true]
          rw [cubeExpect_mul_const, walshChar_orthonormal]
          have hne : prefixFinset s (r.val + 1) ≠ S := by
            intro heq
            have hc := congrArg Finset.card heq
            rw [card_prefixFinset s (Nat.succ_le_of_lt r.isLt), hScard] at hc
            omega
          simp [hne]
        · simp [hlt, cubeExpect_const]
      have hrew : ∀ x, ((h x - h_k x) - g_low x) * (h_k x - αTop * walshChar S x) =
          ((h x - h_k x) * h_k x - (h x - h_k x) * (αTop * walshChar S x)) -
          (g_low x * h_k x - g_low x * (αTop * walshChar S x)) := fun x => by ring
      simp_rw [hrew]
      rw [cubeExpect_sub, cubeExpect_sub, cubeExpect_sub, h1, h2, h3, h4]
      ring
    have hpyth : cubeMSE h (staircaseTarget s α) =
        cubeExpect (fun x => ((h x - h_k x) - g_low x) ^ 2) +
          cubeMSE h_k (fun x => αTop * walshChar S x) := by
      unfold cubeMSE
      have hrew : ∀ x, (h x - staircaseTarget s α x) ^ 2 =
          ((h x - h_k x) - g_low x) ^ 2 +
            2 * (((h x - h_k x) - g_low x) * (h_k x - αTop * walshChar S x)) +
            (h_k x - αTop * walshChar S x) ^ 2 := fun x => by
        rw [htarget x]; ring
      simp_rw [hrew]
      rw [cubeExpect_add, cubeExpect_add, cubeExpect_mul_const, horth]
      ring
    have hscale : cubeMSE h_k (fun x => αTop * walshChar S x) =
        αTop ^ 2 * cubeMSE (fun x => ∑ j : Fin M, (W s j / αTop) * Ψ x j) (walshChar S) := by
      unfold cubeMSE
      have hrew : ∀ x, (h_k x - αTop * walshChar S x) ^ 2 =
          αTop ^ 2 * ((∑ j : Fin M, (W s j / αTop) * Ψ x j) - walshChar S x) ^ 2 := by
        intro x
        have hsum : (∑ j : Fin M, (W s j / αTop) * Ψ x j) = h_k x / αTop := by
          dsimp only [h_k]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        field_simp [hα0]
      simp_rw [hrew]
      exact cubeExpect_mul_const _ _
    have hnn : 0 ≤ cubeExpect (fun x => ((h x - h_k x) - g_low x) ^ 2) :=
      cubeExpect_nonneg fun _ => sq_nonneg _
    have hlb : αTop ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
        cubeMSE h_k (fun x => αTop * walshChar S x) := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_left (hpar fun j => W s j / αTop) (sq_nonneg αTop)
    change αTop ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤ cubeMSE h (staircaseTarget s α)
    linarith

/-- **Fixed-Feature / Lazy-Kernel Worst-Case MSE Lower Bound on Leap-1 Staircase**:
any fixed `S`-blind `M`-dimensional feature map `Φ` (even with oracle readouts `W`) suffers
worst-case population MSE `≥ (α (k - 1))² * (1 - M / C(d, k))` over unknown `k`-staircases. -/
theorem fixed_feature_staircase_worstCase_mse_lower_bound {M k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (α : Fin k → ℝ)
    (Φ : (Fin d → ZMod 2) → Fin M → ℝ)
    (W : (Fin k ↪ Fin d) → Fin M → ℝ) :
    ∃ s : Fin k ↪ Fin d,
      (α ⟨k - 1, by omega⟩) ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
        cubeMSE (fun x => ∑ j : Fin M, W s j * Φ x j) (staircaseTarget s α) := by
  let Ψ : (Fin d → ZMod 2) → Fin M → ℝ := fun x j => walshDegProj k (fun z => Φ z j) x
  obtain ⟨S, hScard, hpar⟩ := walsh_fixed_feature_exists_hard hkd Ψ
  have hlift := staircase_mse_ge_of_proj_parity_lb hk1 α Φ W S hScard hpar
  obtain ⟨s, hs⟩ := hlift
  exact ⟨s, hs⟩

/-- **Correlational Statistical Query (CSQ) Query-Complexity Lower Bound**:
direct delegation to `Theorems.Limits.CSQAndFixedFeature.walsh_csq_query_complexity_lower_bound`. -/
theorem csq_query_complexity_lower_bound {Q k : ℕ}
    (queries : Fin Q → (Fin d → ZMod 2) → ℝ)
    (hunit : ∀ t : Fin Q, cubeExpect (fun x => (queries t x) ^ 2) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hQ : (Q : ℝ) < τ ^ 2 * (d.choose k : ℝ)) :
    ∃ S : Finset (Fin d), S.card = k ∧
      ∀ t : Fin Q, |cubeExpect (fun x => queries t x * walshChar S x)| < τ := by
  let o : CSQOracle (Fin d → ZMod 2) :=
    { queryBudget := Q, tolerance := τ, htol := hτ }
  have hunit' : ∀ t : Fin Q, CSQOracle.UnitVariance (unifCube d) (queries t) := by
    intro t
    unfold CSQOracle.UnitVariance
    rw [integral_unifCube_eq_cubeExpect]
    exact hunit t
  obtain ⟨S, hScard, hsmall, _⟩ := walsh_csq_query_complexity_lower_bound o queries hunit' hQ
  exact ⟨S, hScard, hsmall⟩

end MatchingLowerBounds

/-! ## Section 6: Concrete Separation Witness (`d = 32, k = 3`), `TheoremFamily`, Dominance & `OpenClaim` -/

section WitnessFamiliesAndOpenClaim

/-- Elementary exponential upper bound `exp (-m * x) ≤ (1 + x)⁻¹ ^ m` via `1 + x ≤ exp x`. -/
theorem exp_neg_mul_le_inv_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.exp (-((m : ℝ) * x)) ≤ ((1 + x) ^ m)⁻¹ := by
  have hbase : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpow : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
    calc
      (1 + x) ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by linarith) hbase m
      _ = Real.exp ((m : ℝ) * x) := (Real.exp_nat_mul x m).symm
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- **Concrete Non-Vacuous End-to-End Separation Witness (`d = 32, k = 3`, `|X| = 2^32`)**:
1. Width-`3` `S`-blind feature-learning network (`n = 6000` samples): exact support recovery,
   population MSE `≤ 1/10`, and exact `0-1` zero risk with probability `≥ 99/100`;
2. Every additive model suffers population MSE `≥ 2`;
3. Every fixed `M = 2480`-dimensional feature map suffers worst-case population MSE `≥ 1/2`;
4. Every `Q = 49` unit-variance CSQ queries at tolerance `τ = 1/10` miss some `3`-parity. -/
theorem witness_d32_k3_feature_learning_vs_lazy_separation
    (s : Fin 3 ↪ Fin 32)
    (b : ℝ) (g : Fin 32 → ZMod 2 → ℝ)
    (Φ : (Fin 32 → ZMod 2) → Fin 2480 → ℝ)
    (W : (Fin 3 ↪ Fin 32) → Fin 2480 → ℝ)
    (queries : Fin 49 → (Fin 32 → ZMod 2) → ℝ)
    (hunit : ∀ t : Fin 49, cubeExpect (fun x => (queries t x) ^ 2) ≤ 1) :
    ((99 / 100 : ℝ) ≤
      (sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)}) ∧
    ((2 : ℝ) ≤ cubeMSE (fun x => b + ∑ j : Fin 32, g j (x j)) (staircaseTarget s (fun _ => 1))) ∧
    (∃ s_adv : Fin 3 ↪ Fin 32,
      (1 / 2 : ℝ) ≤
        cubeMSE (fun x => ∑ j : Fin 2480, W s_adv j * Φ x j)
          (staircaseTarget s_adv (fun _ => 1))) ∧
    (∃ S_csq : Finset (Fin 32), S_csq.card = 3 ∧
      ∀ t : Fin 49, |cubeExpect (fun x => queries t x * walshChar S_csq x)| < (1 / 10 : ℝ)) := by
  have hbound : ∀ x : Fin 32 → ZMod 2, |staircaseTarget s (fun _ => 1) x| ≤ 3 := by
    intro x
    calc
      |staircaseTarget s (fun _ => 1) x| ≤ ∑ _r : Fin 3, |(1 : ℝ)| := abs_staircaseTarget_le s _ x
      _ = 3 := by norm_num
  have hmargin : ∀ x : Fin 32 → ZMod 2, (1 : ℝ) ≤ |staircaseTarget s (fun _ => 1) x| :=
    fun x => odd_unit_staircase_margin_ge_one (⟨1, rfl⟩ : Odd 3) s x
  have htail_bound :
      2 * ((3 * 32 : ℕ) : ℝ) * Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) +
      2 * ((3 : ℕ) : ℝ) * Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤
      (1 / 100 : ℝ) := by
    have hexp1 : Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤
        ((1 + (3 : ℝ)) ^ 12)⁻¹ := by
      have hle : -((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2) ≤
          -(((12 : ℕ) : ℝ) * 3) := by norm_num
      exact (Real.exp_le_exp.mpr hle).trans (exp_neg_mul_le_inv_pow (x := 3) (by norm_num) 12)
    have hexp2 : Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤
        ((1 + (1 / 2 : ℝ)) ^ 18)⁻¹ := by
      have hle : -((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2) ≤
          -(((18 : ℕ) : ℝ) * (1 / 2)) := by norm_num
      exact (Real.exp_le_exp.mpr hle).trans (exp_neg_mul_le_inv_pow (x := 1 / 2) (by norm_num) 18)
    have ht1 : 2 * ((3 * 32 : ℕ) : ℝ) *
        Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤ (1 / 200 : ℝ) := by
      calc
        2 * ((3 * 32 : ℕ) : ℝ) *
            Real.exp (-((6000 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2))
            ≤ 2 * ((3 * 32 : ℕ) : ℝ) * ((1 + (3 : ℝ)) ^ 12)⁻¹ :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ (1 / 200 : ℝ) := by norm_num
    have ht2 : 2 * ((3 : ℕ) : ℝ) *
        Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2)) ≤ (1 / 200 : ℝ) := by
      calc
        2 * ((3 : ℕ) : ℝ) *
            Real.exp (-((6000 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2))
            ≤ 2 * ((3 : ℕ) : ℝ) * ((1 + (1 / 2 : ℝ)) ^ 18)⁻¹ :=
              mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ ≤ (1 / 200 : ℝ) := by norm_num
    linarith
  have hprob := staircase_end_to_end_generalization_prob (d := 32) (k := 3) (n := 6000)
    (hk := by norm_num) (s := s) (α := fun _ => 1)
    (B_f := 3) (α_min := 1) (τ := 1 / 3) (η_ro := 1 / 6) (γ₀ := 1) (δ := 1 / 100)
    (hBf := by norm_num) (hbound := hbound) (hα := fun _ => by norm_num)
    (hmargin := hmargin) (hn := by norm_num) (hτ_pos := by norm_num) (hτ := by norm_num)
    (hη := by norm_num) (hγ := by norm_num) (hδ_pos := by norm_num) (hδ := htail_bound)
  have hpart1 : (99 / 100 : ℝ) ≤
      (sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)} := by
    have hmono : (sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)} ≤
        (sampleLaw (unifCube 32) 6000).real
        {samples |
          (∀ j : Fin 32,
            j ∈ staircaseSupport s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3) 3 j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) ≤ (1 / 10 : ℝ)) ∧
          (popZeroOneRisk
            (fun x => (trainedStaircaseParams 3 (labelSamples (staircaseTarget s (fun _ => 1)) samples) (1 / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget s (fun _ => 1)) = 0)} := by
      refine MeasureTheory.measureReal_mono ?_
      intro samples ⟨h1, h2, h3⟩
      exact ⟨h1, h2.trans (by norm_num), h3⟩
    have h99 : (99 / 100 : ℝ) = 1 - 1 / 100 := by norm_num
    rw [h99]
    exact hprob.trans hmono
  have hpart2 : (2 : ℝ) ≤
      cubeMSE (fun x => b + ∑ j : Fin 32, g j (x j)) (staircaseTarget s (fun _ => 1)) := by
    have hadd := additive_model_staircase_mse_lower_bound s (fun _ => 1) b g
    have hsum2 : (∑ r : Fin 3, if 1 ≤ r.val then ((1 : ℝ)) ^ 2 else 0) = 2 := by
      rw [Fin.sum_univ_three]
      norm_num
    linarith
  have hpart3 : ∃ s_adv : Fin 3 ↪ Fin 32,
      (1 / 2 : ℝ) ≤
        cubeMSE (fun x => ∑ j : Fin 2480, W s_adv j * Φ x j)
          (staircaseTarget s_adv (fun _ => 1)) := by
    obtain ⟨s_adv, hlb⟩ := fixed_feature_staircase_worstCase_mse_lower_bound
      (d := 32) (M := 2480) (k := 3) (by norm_num) (by norm_num) (fun _ => 1) Φ W
    have hval : ((1 : ℝ)) ^ 2 * (1 - (2480 : ℝ) / ((Nat.choose 32 3 : ℕ) : ℝ)) = 1 / 2 := by
      have hc : Nat.choose 32 3 = 4960 := by decide
      rw [hc]
      norm_num
    exact ⟨s_adv, by linarith⟩
  have hpart4 : ∃ S_csq : Finset (Fin 32), S_csq.card = 3 ∧
      ∀ t : Fin 49, |cubeExpect (fun x => queries t x * walshChar S_csq x)| < (1 / 10 : ℝ) := by
    have hc : Nat.choose 32 3 = 4960 := by decide
    refine csq_query_complexity_lower_bound (d := 32) (Q := 49) (k := 3)
      queries hunit (by norm_num) ?_
    rw [hc]
    norm_num
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Canonical `Problems.TheoremFamily` Exports & Cross-Module `DominatesVia` -/

/-- Bundled fixed-feature staircase lower-bound instance on `{±1}^d`. -/
structure StaircaseFixedFeatureInstance (d M k : ℕ) where
  α : Fin k → ℝ
  Φ : (Fin d → ZMod 2) → Fin M → ℝ
  W : (Fin k ↪ Fin d) → Fin M → ℝ

/-- Orthogonal Walsh degree-`k` projection embedding a staircase fixed-feature instance into the
general `L²(P)`-orthonormal fixed-feature instance space of `Theorems.Limits.CSQAndFixedFeature`. -/
def staircaseToOrthonormalFixedFeature {d M k : ℕ}
    (I : StaircaseFixedFeatureInstance d M k) :
    OrthonormalFixedFeatureInstance (Fin d → ZMod 2) (Finset (Fin d)) M where
  pop := unifCube d
  concepts := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  family := walshChar (d := d)
  features := fun j x => walshDegProj k (fun z => I.Φ z j) x

/-- `Problems.TheoremFamily` for the fixed-feature worst-case MSE lower bound on leap-1 staircases. -/
def staircase_fixedFeature_theoremFamily (d M k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    TheoremFamily (StaircaseFixedFeatureInstance d M k) where
  region := Set.univ
  conclusion := fun I =>
    ∃ s : Fin k ↪ Fin d,
      (I.α ⟨k - 1, by omega⟩) ^ 2 * (1 - (M : ℝ) / (d.choose k : ℝ)) ≤
        cubeMSE (fun x => ∑ j : Fin M, I.W s j * I.Φ x j) (staircaseTarget s I.α)
  family := .limits
  signature :=
    { observable := .approximation
      operator := .valueBound
      quantifier := .minimax
      modality := .lower }
  proved := fun I _ =>
    fixed_feature_staircase_worstCase_mse_lower_bound hk1 hkd I.α I.Φ I.W

/-- **Kernel-Checked Cross-Module Dominance (`Orthonormal Fixed-Feature ⪰ Staircase Fixed-Feature`)**:
the general Hilbert-space `L²(P)`-orthonormal fixed-feature lower bound
(`CSQAndFixedFeature.orthonormal_fixed_feature_family`) formally dominates
`staircase_fixedFeature_theoremFamily` via the degree-`k` Walsh projection map
`staircaseToOrthonormalFixedFeature`. -/
theorem orthonormal_fixedFeature_dominatesVia_staircase (d M k : ℕ)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    DominatesVia (staircaseToOrthonormalFixedFeature (d := d) (M := M) (k := k))
      (orthonormal_fixed_feature_family (Fin d → ZMod 2) (Finset (Fin d)) M).toClaimSpec
      (staircase_fixedFeature_theoremFamily d M k hk1 hkd).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · intro I _
    refine ⟨?_, walshChar_l2Orthonormal _, fun j => memLp_unifCube _⟩
    have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card = d.choose k := by
      simp
    exact Finset.card_pos.mp (hcard.symm ▸ Nat.choose_pos hkd)
  · intro I _ hgen
    obtain ⟨S, hSmem, hhard⟩ := hgen
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
    have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin d))).card = d.choose k := by
      simp
    refine staircase_mse_ge_of_proj_parity_lb hk1 I.α I.Φ I.W S hScard fun weights => ?_
    have hw := hhard weights
    dsimp only [staircaseToOrthonormalFixedFeature] at hw
    rw [hcard, integral_unifCube_eq_cubeExpect] at hw
    exact hw

/-- Bundled finite-sample staircase feature-learning instance. -/
structure StaircaseLearningInstance (d k n : ℕ) where
  s : Fin k ↪ Fin d
  α : Fin k → ℝ
  B_f : ℝ
  α_min : ℝ
  τ : ℝ
  η_ro : ℝ
  δ : ℝ

/-- `Problems.TheoremFamily` packaging the finite-sample Hoeffding feature-learning tail bound. -/
def staircase_tail_theoremFamily (d k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    TheoremFamily (StaircaseLearningInstance d k n) where
  region := {I |
    0 < I.B_f ∧
    (∀ x, |staircaseTarget I.s I.α x| ≤ I.B_f) ∧
    (∀ r : Fin k, I.α_min ≤ |I.α r|) ∧
    0 < I.τ ∧ 2 * I.τ < I.α_min ∧ 0 < I.η_ro ∧ 0 ≤ I.δ ∧
    2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * I.τ ^ 2 / (2 * I.B_f ^ 2)) +
      2 * (k : ℝ) * Real.exp (-(n : ℝ) * I.η_ro ^ 2 / (2 * I.B_f ^ 2)) ≤ I.δ}
  conclusion := fun I =>
    1 - I.δ ≤
      (sampleLaw (unifCube d) n).real
        {samples |
          (∀ j : Fin d,
            j ∈ staircaseSupport I.s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget I.s I.α) samples) I.τ k j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget I.s I.α) samples) I.τ).forward
              staircaseActFn (embedBool x))
            (staircaseTarget I.s I.α) ≤ (k : ℝ) * I.η_ro ^ 2)}
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun I hI => by
    rcases hI with ⟨hBf, hbound, hα, hτ_pos, hτ, hη, hδ0, hδ⟩
    have htail := staircase_end_to_end_feature_learning_tail hk I.s I.α hBf hbound hα hn hτ_pos hτ hη
    have htail' : sampleLaw (unifCube d) n _ ≤ ENNReal.ofReal I.δ :=
      htail.trans (ENNReal.ofReal_le_ofReal hδ)
    refine prob_good_of_tail_le hδ0 ?_ htail'
    intro samples hnot hgood
    exact hnot ⟨hgood.2.1, hgood.2.2.1⟩

/-- Bundled explicit sample-complexity staircase learning instance. -/
structure StaircaseSampleComplexityInstance (d k n : ℕ) where
  s : Fin k ↪ Fin d
  α : Fin k → ℝ
  B_f : ℝ
  α_min : ℝ
  ε : ℝ
  δ : ℝ

/-- Canonical specialization map setting `τ = α_min / 3` and `η_ro = √(ε / k)`. -/
def staircaseSampleComplexityToTail {d k n : ℕ}
    (I : StaircaseSampleComplexityInstance d k n) :
    StaircaseLearningInstance d k n where
  s := I.s
  α := I.α
  B_f := I.B_f
  α_min := I.α_min
  τ := I.α_min / 3
  η_ro := Real.sqrt (I.ε / (k : ℝ))
  δ := I.δ

/-- `Problems.TheoremFamily` packaging `staircase_sample_complexity_generalization`. -/
def staircase_sampleComplexity_theoremFamily (d k n : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    TheoremFamily (StaircaseSampleComplexityInstance d k n) where
  region := {I |
    0 < I.B_f ∧
    (∀ x, |staircaseTarget I.s I.α x| ≤ I.B_f) ∧
    0 < I.α_min ∧
    (∀ r : Fin k, I.α_min ≤ |I.α r|) ∧
    0 < I.ε ∧ 0 < I.δ ∧
    18 * I.B_f ^ 2 / I.α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / I.δ) ≤ (n : ℝ) ∧
    2 * (k : ℝ) * I.B_f ^ 2 / I.ε * Real.log (4 * (k : ℝ) / I.δ) ≤ (n : ℝ)}
  conclusion := fun I =>
    1 - I.δ ≤
      (sampleLaw (unifCube d) n).real
        {samples |
          (∀ j : Fin d,
            j ∈ staircaseSupport I.s ↔
              learnedWeightsAfter (labelSamples (staircaseTarget I.s I.α) samples) (I.α_min / 3) k j =
                Real.pi / 2) ∧
          (cubeMSE
            (fun x => (trainedStaircaseParams k (labelSamples (staircaseTarget I.s I.α) samples) (I.α_min / 3)).forward
              staircaseActFn (embedBool x))
            (staircaseTarget I.s I.α) ≤ I.ε)}
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  proved := fun I hI => by
    rcases hI with ⟨hBf, hbound, hα_pos, hα, hε, hδ, hn1, hn2⟩
    exact staircase_sample_complexity_generalization hk hd I.s I.α hBf hbound hα_pos hα hε hδ hn hn1 hn2

/-- **Kernel-Checked Dominance (`Staircase Hoeffding Tail ⪰ Logarithmic Sample Complexity`)**:
the general Hoeffding tail family `staircase_tail_theoremFamily` formally dominates
`staircase_sampleComplexity_theoremFamily` via `staircaseSampleComplexityToTail`. -/
theorem staircase_tail_dominatesVia_sampleComplexity (d k n : ℕ)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    DominatesVia (staircaseSampleComplexityToTail (d := d) (k := k) (n := n))
      (staircase_tail_theoremFamily d k n hk hn).toClaimSpec
      (staircase_sampleComplexity_theoremFamily d k n hk hd hn).toClaimSpec := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨hBf, hbound, hα_pos, hα, hε, hδ, hn1, hn2⟩
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hkd_pos : (0 : ℝ) < ((k * d : ℕ) : ℝ) := by
      push_cast
      exact mul_pos hk_pos hd_pos
    have hη_sq : (Real.sqrt (I.ε / (k : ℝ))) ^ 2 = I.ε / (k : ℝ) :=
      Real.sq_sqrt (div_pos hε hk_pos).le
    have hterm1 : 2 * ((k * d : ℕ) : ℝ) *
        Real.exp (-(n : ℝ) * (I.α_min / 3) ^ 2 / (2 * I.B_f ^ 2)) ≤ I.δ / 2 := by
      have hcoeff : 0 < 2 * ((k * d : ℕ) : ℝ) := by positivity
      have hexp_le : -(n : ℝ) * (I.α_min / 3) ^ 2 / (2 * I.B_f ^ 2) ≤
          -Real.log (4 * ((k * d : ℕ) : ℝ) / I.δ) := by
        have hrate : (I.α_min / 3) ^ 2 / (2 * I.B_f ^ 2) = I.α_min ^ 2 / (18 * I.B_f ^ 2) := by
          field_simp [hBf.ne']
          ring
        have hmul := mul_le_mul_of_nonneg_left hn1
          (div_nonneg (sq_nonneg I.α_min) (by positivity : (0 : ℝ) ≤ 18 * I.B_f ^ 2))
        have hsimp : I.α_min ^ 2 / (18 * I.B_f ^ 2) *
            (18 * I.B_f ^ 2 / I.α_min ^ 2 * Real.log (4 * ((k * d : ℕ) : ℝ) / I.δ)) =
            Real.log (4 * ((k * d : ℕ) : ℝ) / I.δ) := by
          field_simp [hBf.ne', hα_pos.ne']
        rw [hsimp] at hmul
        have hlhs : -(n : ℝ) * (I.α_min / 3) ^ 2 / (2 * I.B_f ^ 2) =
            -(I.α_min ^ 2 / (18 * I.B_f ^ 2) * (n : ℝ)) := by
          rw [← hrate]
          ring
        linarith
      calc
        2 * ((k * d : ℕ) : ℝ) * Real.exp (-(n : ℝ) * (I.α_min / 3) ^ 2 / (2 * I.B_f ^ 2))
            ≤ 2 * ((k * d : ℕ) : ℝ) * Real.exp (-Real.log (4 * ((k * d : ℕ) : ℝ) / I.δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hcoeff.le
        _ = 2 * ((k * d : ℕ) : ℝ) * (4 * ((k * d : ℕ) : ℝ) / I.δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = I.δ / 2 := by
              field_simp [hkd_pos.ne', hδ.ne']
              ring
    have hterm2 : 2 * (k : ℝ) *
        Real.exp (-(n : ℝ) * (Real.sqrt (I.ε / (k : ℝ))) ^ 2 / (2 * I.B_f ^ 2)) ≤ I.δ / 2 := by
      have hcoeff : 0 < 2 * (k : ℝ) := by positivity
      have hexp_le : -(n : ℝ) * (Real.sqrt (I.ε / (k : ℝ))) ^ 2 / (2 * I.B_f ^ 2) ≤
          -Real.log (4 * (k : ℝ) / I.δ) := by
        have hrate : (Real.sqrt (I.ε / (k : ℝ))) ^ 2 / (2 * I.B_f ^ 2) =
            I.ε / (2 * (k : ℝ) * I.B_f ^ 2) := by
          rw [hη_sq]
          field_simp [hk_pos.ne', hBf.ne']
        have hmul := mul_le_mul_of_nonneg_left hn2
          (div_nonneg hε.le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) * I.B_f ^ 2))
        have hsimp : I.ε / (2 * (k : ℝ) * I.B_f ^ 2) *
            (2 * (k : ℝ) * I.B_f ^ 2 / I.ε * Real.log (4 * (k : ℝ) / I.δ)) =
            Real.log (4 * (k : ℝ) / I.δ) := by
          field_simp [hBf.ne', hk_pos.ne', hε.ne']
        rw [hsimp] at hmul
        have hlhs : -(n : ℝ) * (Real.sqrt (I.ε / (k : ℝ))) ^ 2 / (2 * I.B_f ^ 2) =
            -(I.ε / (2 * (k : ℝ) * I.B_f ^ 2) * (n : ℝ)) := by
          rw [← hrate]
          ring
        linarith
      calc
        2 * (k : ℝ) * Real.exp (-(n : ℝ) * (Real.sqrt (I.ε / (k : ℝ))) ^ 2 / (2 * I.B_f ^ 2))
            ≤ 2 * (k : ℝ) * Real.exp (-Real.log (4 * (k : ℝ) / I.δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hcoeff.le
        _ = 2 * (k : ℝ) * (4 * (k : ℝ) / I.δ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = I.δ / 2 := by
              field_simp [hk_pos.ne', hδ.ne']
              ring
    dsimp only [staircase_tail_theoremFamily, staircaseSampleComplexityToTail]
    exact ⟨hBf, hbound, hα, by linarith, by linarith, Real.sqrt_pos.mpr (div_pos hε hk_pos),
      hδ.le, by linarith⟩
  · rintro I ⟨_, _, _, _, hε, _, _, _⟩ htail
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hkη : (k : ℝ) * (Real.sqrt (I.ε / (k : ℝ))) ^ 2 = I.ε := by
      rw [Real.sq_sqrt (div_pos hε hk_pos).le]
      field_simp [hk_pos.ne']
    dsimp only [staircase_tail_theoremFamily, staircase_sampleComplexity_theoremFamily,
      staircaseSampleComplexityToTail] at htail ⊢
    rwa [hkη] at htail

/-! ### First-Class Zero-`sorry` `Problems.OpenClaim`: Unrestricted Random-Init GD on Pure `k`-Parity -/

/-- One simultaneous full-batch empirical gradient descent step on BOTH layers `(W₁, w₂)` of
`SmoothTwoLayerParams d m` with activation `σ`, learning rates `(η₁, η₂)`, and L2 weight decay `wd`,
using the exact `HasDerivAt` gradients `empLossGradW1` and `empLossGradW2`. -/
def jointEmpiricalGDStep {d m n : ℕ} (σ : ℝ → ℝ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (η₁ η₂ wd : ℝ)
    (p : SmoothTwoLayerParams d m) : SmoothTwoLayerParams d m where
  W₁ := fun a j => (1 - η₁ * wd) * p.W₁ a j - η₁ * empLossGradW1 σ D p a j
  w₂ := fun r => (1 - η₂ * wd) * p.w₂ r - η₂ * empLossGradW2 σ D p r

/-- `T` steps of unrestricted joint empirical gradient descent from initial parameters `p₀`. -/
def jointEmpiricalGDTrajectory {d m n : ℕ} (σ : ℝ → ℝ)
    (D : Fin n → (Fin d → ZMod 2) × ℝ) (η₁ η₂ wd : ℝ) (T : ℕ)
    (p₀ : SmoothTwoLayerParams d m) : SmoothTwoLayerParams d m :=
  (jointEmpiricalGDStep σ D η₁ η₂ wd)^[T] p₀

/-- Parameter regime `(d, k, ε, δ)` for the pure `k`-sparse parity unrestricted GD conjecture. -/
structure PureSparseParityRegime where
  d : ℕ
  k : ℕ
  ε : ℝ
  δ : ℝ

/-- Admissible regime `{r | 2 ≤ r.k ≤ r.d ∧ 0 < r.ε < 1/2 ∧ 0 < r.δ < 1/2}`. -/
def pureSparseParityRegimeRegion : Set PureSparseParityRegime :=
  {r | 2 ≤ r.k ∧ r.k ≤ r.d ∧ 0 < r.ε ∧ r.ε < 1 / 2 ∧ 0 < r.δ ∧ r.δ < 1 / 2}

/-- Every regime in `pureSparseParityRegimeRegion` admits a kernel-verified `WellPosedWitnessed`
unknown-support `k`-sparse parity setup in `Assumptions.Instances.SparseParity.kSparseRegion`. -/
theorem pureSparseParityRegime_kSparse_wellPosedWitnessed {r : PureSparseParityRegime}
    (hr : r ∈ pureSparseParityRegimeRegion) (n : ℕ) :
    WellPosedWitnessed
      (SparseParity.kSparseRegion r.d r.k (ZMod 2)
        ((Fin r.d → ZMod 2) → ZMod 2) ((Fin r.d → ZMod 2) → ZMod 2) n) :=
  SparseParity.kSparseRegion_wellPosedWitnessed hr.2.1 n

/-- Tier-A non-vacuity witness for `pureSparseParityRegimeRegion` at `(d = 2, k = 2, ε = 1/4, δ = 1/4)`
(corresponding to 2-bit XOR, jointly witnessed on `SparseParity.kSparseRegion`). -/
theorem pureSparseParityRegime_witnessed : Witnessed pureSparseParityRegimeRegion := by
  refine ⟨⟨2, 2, 1 / 4, 1 / 4⟩, ?_⟩
  refine ⟨le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Per-regime unrestricted joint GD conclusion parameterized by universal complexity constants
`(C_w, C_T, C_n, p_w)`. -/
def pureSparseParitySGDBudgetConclusion (C_w C_T C_n p_w : ℕ)
    (r : PureSparseParityRegime) : Prop :=
  ∃ (m n T : ℕ) (η₁ η₂ wd : ℝ) (σ : ℝ → ℝ)
    (Ω : Type) (_ : MeasurableSpace Ω) (initLaw : Measure Ω) (_ : IsProbabilityMeasure initLaw)
    (initNet : Ω → SmoothTwoLayerParams r.d m),
    Differentiable ℝ σ ∧
    1 ≤ m ∧ m ≤ C_w * r.d ^ p_w ∧
    1 ≤ n ∧ (n : ℝ) ≤ (C_n : ℝ) * (r.d : ℝ) ^ (r.k - 1) * Real.log ((r.d : ℝ) / r.δ) / r.ε ∧
    1 ≤ T ∧ T ≤ C_T * r.d ^ r.k ∧
    0 < η₁ ∧ 0 < η₂ ∧ 0 ≤ wd ∧
    (∀ (π : Equiv.Perm (Fin r.d)) (E : Set (SmoothTwoLayerParams r.d m)),
      initLaw ((fun ω => permuteParams π (initNet ω)) ⁻¹' E) = initLaw (initNet ⁻¹' E)) ∧
    ∀ (S : Finset (Fin r.d)), S.card = r.k →
      1 - r.δ ≤
        ((initLaw.prod (sampleLaw (unifCube r.d) n)).real
          {p : Ω × (Fin n → Fin r.d → ZMod 2) |
            cubeMSE
              (fun x =>
                (jointEmpiricalGDTrajectory σ (labelSamples (walshChar S) p.2) η₁ η₂ wd T
                  (initNet p.1)).forward σ (embedBool x))
              (walshChar S) ≤ r.ε})

/-- **First-Class Zero-`sorry` `Problems.OpenClaim` (`S2-GAP-12`)**:
*Unrestricted Random-Init Joint GD on Pure `k`-Sparse Parity (`k ≥ 2`, leap `k`)* for a given
universal complexity budget `(C_w, C_T, C_n, p_w)`. Carries a mandatory kernel-proved Tier-A
non-vacuity witness (`pureSparseParityRegime_witnessed`) and NO `proved` field (zero `sorry`). -/
def openClaim_unrestrictedRandomInitSGD_pureSparseParity (C_w C_T C_n p_w : ℕ) :
    OpenClaim PureSparseParityRegime where
  region := pureSparseParityRegimeRegion
  conclusion := pureSparseParitySGDBudgetConclusion C_w C_T C_n p_w
  family := .representation
  signature :=
    { observable := .populationRisk
      operator := .valueBound
      quantifier := .highProb
      modality := .upper }
  id := "OpenFrontier.SparseParity.UnrestrictedRandomInitSGD"
  nonvacuous := pureSparseParityRegime_witnessed
  description :=
    "Whether unrestricted joint empirical GD from S-blind permutation-invariant random " ++
    "initialization on a poly(d)-width smooth two-layer network learns every pure k-sparse " ++
    "parity (k ≥ 2) in O(d^(k-1) log(d/δ) / ε) samples and poly(d^k) steps, strictly beating " ++
    "the Ω(d^k) CSQ barrier."

/-- Exact uniform open-frontier conjecture on pure `k`-sparse parity (matching legacy
`OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity`, now grounded on `SmoothTwoLayerParams`). -/
def OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity : Prop :=
  ∃ (C_w C_T C_n p_w : ℕ), 0 < C_w ∧ 0 < C_T ∧ 0 < C_n ∧
    ∀ (d k : ℕ), 2 ≤ k → k ≤ d →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      pureSparseParitySGDBudgetConclusion C_w C_T C_n p_w ⟨d, k, ε, δ⟩

/-- Exact equivalence linking the uniform open conjecture to resolving the first-class
`Problems.OpenClaim` for some universal positive constants `(C_w, C_T, C_n, p_w)`. -/
theorem openFrontier_iff_exists_budget_holds :
    OpenFrontier_UnrestrictedRandomInitSGD_PureSparseParity ↔
      ∃ (C_w C_T C_n p_w : ℕ), 0 < C_w ∧ 0 < C_T ∧ 0 < C_n ∧
        Holds (openClaim_unrestrictedRandomInitSGD_pureSparseParity C_w C_T C_n p_w).region
          (openClaim_unrestrictedRandomInitSGD_pureSparseParity C_w C_T C_n p_w).conclusion := by
  constructor
  · rintro ⟨C_w, C_T, C_n, p_w, hCw, hCT, hCn, h⟩
    refine ⟨C_w, C_T, C_n, p_w, hCw, hCT, hCn, fun r hr => ?_⟩
    rcases r with ⟨d, k, ε, δ⟩
    rcases hr with ⟨hk2, hkd, hε0, hε1, hδ0, hδ1⟩
    exact h d k hk2 hkd ε δ hε0 hε1 hδ0 hδ1
  · rintro ⟨C_w, C_T, C_n, p_w, hCw, hCT, hCn, h⟩
    refine ⟨C_w, C_T, C_n, p_w, hCw, hCT, hCn, fun d k hk2 hkd ε δ hε0 hε1 hδ0 hδ1 => ?_⟩
    exact h ⟨d, k, ε, δ⟩ ⟨hk2, hkd, hε0, hε1, hδ0, hδ1⟩

end WitnessFamiliesAndOpenClaim

end OpenTheory.Theorems.Instances.SparseParity.FeatureLearning
