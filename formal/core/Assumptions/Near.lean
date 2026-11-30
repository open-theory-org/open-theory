import Assumptions.Task
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Regions up to a distance: `Near`

A region of the assumption space is defined by exact primitives ("the target is linear", "the
population is invariant"). A real task is never exactly in such a region; at best it is close to
one. This file gives each world axis **one** distance and turns every region into its
neighbourhoods, so that the bridge (`Bridge.*`) can say "this task is in `Near ε R`" and
transfer theorems can say what holds on `Near ε R`.

| Axis | Distance | Neighbourhood |
| --- | --- | --- |
| task (deterministic) | `taskDist P f g = P {x | f x ≠ g x}` (disagreement under the population) | `Near ε T`: the target is within `ε` of the target set `T` |
| population | `ipmDist 𝒯 P Q = ⨆ t ∈ 𝒯, |∫ t dP - ∫ t dQ|` (integral probability metric of a class `𝒯` of bounded measurable tests, `TestClass`) | `NearPopulation 𝒯 ε 𝔓` (finite laws only) |

**Scope of the task distance.** It is stated for deterministic tasks (`Task.Deterministic`).
For general Markov kernels the natural choice is `∫ TV(κ x, κ' x) dP`, but the pinned Mathlib has
no total-variation distance between measures, so noisy tasks are not covered here.

The task distance is the one the testers of `Bridge.Tester` measure (their violation rates are
bounded below by it through `Bridge.LocalToGlobal`), and the one the transfer theorems of
`Bridge.Transfer` pay for. All distances are `ℝ≥0∞`-valued so that `⨅` and `⨆` are true infima
and suprema. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace OpenTheory.Assumptions

variable {X Y : Type*} [MeasurableSpace X]

/-! ## Task distance -/

/-- Disagreement distance of two deterministic targets under the population `P`: the mass of
the inputs on which they differ. -/
def taskDist (P : Measure X) (f g : X → Y) : ℝ≥0∞ := P {x | f x ≠ g x}

/-- Distance from a target to a set of targets (a task region): `⨅ g ∈ T, taskDist P f g`.

Conventions: the infimum need not be attained (`distToSet P f T ≤ ε` gives, for every `ε' > ε`,
a `g ∈ T` with `taskDist P f g < ε'`: `exists_taskDist_lt_of_distToSet_lt`), and the distance
to the empty set is `⊤` (`distToSet_empty`). -/
def distToSet (P : Measure X) (f : X → Y) (T : Set (X → Y)) : ℝ≥0∞ :=
  ⨅ g ∈ T, taskDist P f g

variable {P : Measure X} {f g h : X → Y} {T T' : Set (X → Y)}

@[simp] theorem taskDist_self (P : Measure X) (f : X → Y) : taskDist P f f = 0 := by
  simp [taskDist]

theorem taskDist_comm (P : Measure X) (f g : X → Y) : taskDist P f g = taskDist P g f := by
  simp only [taskDist, ne_comm]

/-- The task distance is a pseudometric: the triangle inequality. -/
theorem taskDist_triangle (P : Measure X) (f g h : X → Y) :
    taskDist P f h ≤ taskDist P f g + taskDist P g h := by
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hx (hc.1.trans hc.2)

/-- Distance zero is almost-everywhere equality. -/
theorem taskDist_eq_zero_iff : taskDist P f g = 0 ↔ f =ᵐ[P] g := by
  rw [Filter.EventuallyEq, ae_iff]
  rfl

theorem taskDist_le_one [IsProbabilityMeasure P] (f g : X → Y) : taskDist P f g ≤ 1 :=
  prob_le_one

theorem distToSet_le (hg : g ∈ T) : distToSet P f T ≤ taskDist P f g :=
  biInf_le _ hg

theorem distToSet_of_mem (hf : f ∈ T) : distToSet P f T = 0 :=
  le_antisymm ((distToSet_le hf).trans_eq (taskDist_self P f)) bot_le

/-- A larger region is closer. -/
theorem distToSet_anti (h : T ⊆ T') : distToSet P f T' ≤ distToSet P f T :=
  le_iInf₂ fun _ hg => distToSet_le (h hg)

@[simp] theorem distToSet_empty : distToSet P f (∅ : Set (X → Y)) = ⊤ := by
  simp [distToSet]

/-- Below any `r` above the distance there is a target of `T` closer than `r`. -/
theorem exists_taskDist_lt_of_distToSet_lt {r : ℝ≥0∞} (h : distToSet P f T < r) :
    ∃ g ∈ T, taskDist P f g < r := by
  simpa [distToSet, iInf_lt_iff] using h

/-- The distance to a set is `1`-Lipschitz in the target. -/
theorem distToSet_le_add (P : Measure X) (f h : X → Y) (T : Set (X → Y)) :
    distToSet P f T ≤ taskDist P f h + distToSet P h T :=
  le_trans (le_iInf₂ fun g hg => (distToSet_le hg).trans (taskDist_triangle P f h g))
    (by rw [distToSet, ENNReal.add_iInf]; exact le_iInf fun g => by
          rw [ENNReal.add_iInf]; exact le_iInf fun hg => iInf₂_le g hg)

/-! ## Task neighbourhoods of a region -/

section Regions

variable {O Θ U : Type*} [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- The region of settings whose task is noiseless with a target in `T`. -/
def TaskIn (T : Set (X → Y)) : Region X Y O Θ U n :=
  {s | ∃ f ∈ T, Task.Deterministic s.task f}

/-- The settings whose task is noiseless with a target `ε`-close to the target set `T`, the
distance being measured under the setting's own population.

Conventions (inherited from `distToSet`):
* the closeness is to an infimum, which need not be attained: a setting of `Near ε T` has, for
  every `ε' > ε`, a target of `T` within `ε'`, but possibly none within `ε`;
* `ε = ⊤` is no constraint: `Near ⊤ T` contains every noiseless setting, even for `T = ∅`
  (`near_top`). For finite `ε`, membership forces `T` to be nonempty (`Near.nonempty`). The
  transfer theorems of `Bridge.Transfer` assume `ε ≠ ⊤`. -/
def Near (ε : ℝ≥0∞) (T : Set (X → Y)) : Region X Y O Θ U n :=
  {s | ∃ f, Task.Deterministic s.task f ∧ distToSet s.population f T ≤ ε}

theorem Near.mono {ε ε' : ℝ≥0∞} (hε : ε ≤ ε') :
    (Near ε T : Region X Y O Θ U n) ⊆ Near ε' T :=
  fun _ ⟨f, hf, hd⟩ => ⟨f, hf, hd.trans hε⟩

/-- A larger target set has larger neighbourhoods. -/
theorem Near.mono_set {ε : ℝ≥0∞} (h : T ⊆ T') :
    (Near ε T : Region X Y O Θ U n) ⊆ Near ε T' :=
  fun _ ⟨f, hf, hd⟩ => ⟨f, hf, (distToSet_anti h).trans hd⟩

/-- The exact region is inside its zero neighbourhood. -/
theorem taskIn_subset_near_zero : (TaskIn T : Region X Y O Θ U n) ⊆ Near 0 T :=
  fun _ ⟨f, hfT, hf⟩ => ⟨f, hf, (distToSet_of_mem hfT).le⟩

theorem taskIn_subset_near (ε : ℝ≥0∞) : (TaskIn T : Region X Y O Θ U n) ⊆ Near ε T :=
  taskIn_subset_near_zero.trans (Near.mono bot_le)

/-- `Near ⊤ T` is the region of all noiseless settings, whatever `T` (even `T = ∅`). -/
theorem near_top (T : Set (X → Y)) :
    (Near ⊤ T : Region X Y O Θ U n) = {s | ∃ f, Task.Deterministic s.task f} := by
  ext s
  exact ⟨fun ⟨f, hf, _⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨f, hf, le_top⟩⟩

/-- A finite neighbourhood of `T` is empty unless `T` is nonempty. -/
theorem Near.nonempty {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {s : Setting X Y O Θ U n} (hs : s ∈ Near ε T) :
    T.Nonempty := by
  obtain ⟨f, -, hd⟩ := hs
  by_contra hT
  rw [Set.not_nonempty_iff_eq_empty.mp hT, distToSet_empty] at hd
  exact hε (top_le_iff.mp hd)

end Regions

/-! ## Population distance: integral probability metric of a test class -/

/-- A class of measurable test functions with a **uniform** bound `bound` on their absolute
values. Measurability and boundedness make every test integrable against every finite measure
(`TestClass.integrable`), and the uniform bound makes `ipmDist` finite between finite measures
(`ipmDist_le`). -/
structure TestClass (X : Type*) [MeasurableSpace X] where
  /-- The tests. -/
  tests : Set (X → ℝ)
  /-- A bound on the absolute value of every test. -/
  bound : ℝ
  measurable : ∀ t ∈ tests, Measurable t
  bounded : ∀ t ∈ tests, ∀ x, |t x| ≤ bound

namespace TestClass

/-- A class of measurable tests with values in `[0, 1]` (uniform bound `1`). -/
def ofUnitInterval (𝒯 : Set (X → ℝ)) (hm : ∀ t ∈ 𝒯, Measurable t)
    (hb : ∀ t ∈ 𝒯, ∀ x, t x ∈ Set.Icc (0 : ℝ) 1) : TestClass X where
  tests := 𝒯
  bound := 1
  measurable := hm
  bounded t ht x := abs_le.mpr ⟨by linarith [(hb t ht x).1], (hb t ht x).2⟩

@[simp] theorem ofUnitInterval_tests (𝒯 : Set (X → ℝ)) (hm) (hb) :
    (ofUnitInterval 𝒯 hm hb).tests = 𝒯 := rfl

@[simp] theorem ofUnitInterval_bound (𝒯 : Set (X → ℝ)) (hm) (hb) :
    (ofUnitInterval 𝒯 hm hb).bound = 1 := rfl

/-- Every test is integrable against every finite measure. -/
theorem integrable (𝒯 : TestClass X) {t : X → ℝ} (ht : t ∈ 𝒯.tests) (P : Measure X)
    [IsFiniteMeasure P] : Integrable t P :=
  Integrable.of_bound (𝒯.measurable t ht).aestronglyMeasurable 𝒯.bound
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact 𝒯.bounded t ht x)

end TestClass

/-- The integral probability metric of the test class `𝒯` between two **finite** measures:
`⨆ t ∈ 𝒯, |∫ t dP - ∫ t dQ|`. Finiteness is required by the signature, so every integral is the
genuine integral of an integrable function (`TestClass.integrable`); infinite measures such as
the counting measure on `ℕ` are rejected by type checking. It is at most
`bound · (P univ + Q univ)` (`ipmDist_le`).

Readings, by unfolding the definition (not formalized further here): for **probability**
measures and the indicators of the measurable sets it is `sup_A |P A - Q A|`, the
total-variation distance (for finite measures of unequal mass this supremum is not
`½ ‖P - Q‖`); for a finite class it is what a finite battery of statistics can see. -/
def ipmDist (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ℝ≥0∞ :=
  ⨆ t ∈ 𝒯.tests, ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|

variable {𝒯 𝒯' : TestClass X}

@[simp] theorem ipmDist_self (𝒯 : TestClass X) (P : Measure X) [IsFiniteMeasure P] :
    ipmDist 𝒯 P P = 0 := by
  simp [ipmDist]

theorem ipmDist_comm (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : ipmDist 𝒯 P Q = ipmDist 𝒯 Q P := by
  simp only [ipmDist, abs_sub_comm]

theorem ipmDist_triangle (𝒯 : TestClass X) (P Q R : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    ipmDist 𝒯 P R ≤ ipmDist 𝒯 P Q + ipmDist 𝒯 Q R := by
  refine iSup₂_le fun t ht => ?_
  calc ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂R|
      ≤ ENNReal.ofReal (|∫ x, t x ∂P - ∫ x, t x ∂Q| + |∫ x, t x ∂Q - ∫ x, t x ∂R|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q| +
          ENNReal.ofReal |∫ x, t x ∂Q - ∫ x, t x ∂R| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ ipmDist 𝒯 P Q + ipmDist 𝒯 Q R :=
        add_le_add (le_iSup₂ (f := fun t (_ : t ∈ 𝒯.tests) =>
            ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|) t ht)
          (le_iSup₂ (f := fun t (_ : t ∈ 𝒯.tests) =>
            ENNReal.ofReal |∫ x, t x ∂Q - ∫ x, t x ∂R|) t ht)

/-- More tests separate more. -/
theorem ipmDist_mono (h : 𝒯.tests ⊆ 𝒯'.tests) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : ipmDist 𝒯 P Q ≤ ipmDist 𝒯' P Q :=
  iSup₂_le fun t ht => le_iSup₂ (f := fun t (_ : t ∈ 𝒯'.tests) =>
    ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|) t (h ht)

/-- Each test is controlled by the metric. -/
theorem abs_integral_sub_le_ipmDist {t : X → ℝ} (ht : t ∈ 𝒯.tests) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q| ≤ ipmDist 𝒯 P Q :=
  le_iSup₂ (f := fun t (_ : t ∈ 𝒯.tests) => ENNReal.ofReal |∫ x, t x ∂P - ∫ x, t x ∂Q|) t ht

/-- The metric vanishes exactly when every test has the same integral under both measures. -/
theorem ipmDist_eq_zero_iff (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    ipmDist 𝒯 P Q = 0 ↔ ∀ t ∈ 𝒯.tests, ∫ x, t x ∂P = ∫ x, t x ∂Q := by
  simp only [ipmDist, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero]

/-- If the constant test `1` is in the class, the metric sees the difference of total masses. In
particular a finite measure and the zero measure are at positive distance unless the former is
zero. -/
theorem abs_real_univ_sub_le_ipmDist (h1 : (fun _ => (1 : ℝ)) ∈ 𝒯.tests) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ENNReal.ofReal |P.real Set.univ - Q.real Set.univ| ≤ ipmDist 𝒯 P Q := by
  simpa using abs_integral_sub_le_ipmDist h1 P Q

/-- If every test is bounded by `C`, the metric between finite measures is at most
`C (P univ + Q univ)`. -/
theorem ipmDist_le_of_bound (𝒯 : TestClass X) {C : ℝ} (hC : ∀ t ∈ 𝒯.tests, ∀ x, |t x| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ipmDist 𝒯 P Q ≤ ENNReal.ofReal (C * (P.real Set.univ + Q.real Set.univ)) := by
  refine iSup₂_le fun t ht => ENNReal.ofReal_le_ofReal ?_
  have hP : |∫ x, t x ∂P| ≤ C * P.real Set.univ := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := C)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC t ht x)
    rwa [Real.norm_eq_abs] at h
  have hQ : |∫ x, t x ∂Q| ≤ C * Q.real Set.univ := by
    have h := norm_integral_le_of_norm_le_const (μ := Q) (C := C)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC t ht x)
    rwa [Real.norm_eq_abs] at h
  calc |∫ x, t x ∂P - ∫ x, t x ∂Q| ≤ |∫ x, t x ∂P| + |∫ x, t x ∂Q| := abs_sub _ _
    _ ≤ C * (P.real Set.univ + Q.real Set.univ) := by linarith

/-- Between finite measures the metric is at most `bound · (P univ + Q univ)` for the uniform
bound of the class; in particular it is finite (`ipmDist_ne_top`) and at most `2 · bound`
between probability measures. -/
theorem ipmDist_le (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    ipmDist 𝒯 P Q ≤ ENNReal.ofReal (𝒯.bound * (P.real Set.univ + Q.real Set.univ)) :=
  ipmDist_le_of_bound 𝒯 𝒯.bounded P Q

theorem ipmDist_ne_top (𝒯 : TestClass X) (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] : ipmDist 𝒯 P Q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ipmDist_le 𝒯 P Q)

section Regions

variable {O Θ U : Type*} [MeasurableSpace Y] [MeasurableSpace U] {n : ℕ}

/-- The settings with a finite population within `ε` of some finite law of `𝔓`, as seen by the
tests `𝒯`. Finiteness of both laws is part of the definition (and required by `ipmDist`). -/
def NearPopulation (𝒯 : TestClass X) (ε : ℝ≥0∞) (𝔓 : Set (Measure X)) :
    Region X Y O Θ U n :=
  {s | ∃ (_ : IsFiniteMeasure s.population) (Q : Measure X) (_ : IsFiniteMeasure Q),
    Q ∈ 𝔓 ∧ ipmDist 𝒯 s.population Q ≤ ε}

theorem NearPopulation.mono {𝔓 : Set (Measure X)} {ε ε' : ℝ≥0∞} (hε : ε ≤ ε') :
    (NearPopulation 𝒯 ε 𝔓 : Region X Y O Θ U n) ⊆ NearPopulation 𝒯 ε' 𝔓 :=
  fun _ ⟨hP, Q, hQf, hQ, hd⟩ => ⟨hP, Q, hQf, hQ, hd.trans hε⟩

/-- Fewer tests, larger neighbourhoods. -/
theorem NearPopulation.anti_tests {𝔓 : Set (Measure X)} {ε : ℝ≥0∞}
    (h : 𝒯.tests ⊆ 𝒯'.tests) :
    (NearPopulation 𝒯' ε 𝔓 : Region X Y O Θ U n) ⊆ NearPopulation 𝒯 ε 𝔓 :=
  fun _ ⟨hP, Q, hQf, hQ, hd⟩ => ⟨hP, Q, hQf, hQ, (ipmDist_mono h _ _).trans hd⟩

/-- Every setting whose population is a finite law of `𝔓` is in each neighbourhood of `𝔓`. -/
theorem subset_nearPopulation {𝔓 : Set (Measure X)} (ε : ℝ≥0∞) :
    {s : Setting X Y O Θ U n | s.population ∈ 𝔓 ∧ IsFiniteMeasure s.population} ⊆
      NearPopulation 𝒯 ε 𝔓 :=
  fun s hs => ⟨hs.2, s.population, hs.2, hs.1, by simp⟩

end Regions

end OpenTheory.Assumptions
