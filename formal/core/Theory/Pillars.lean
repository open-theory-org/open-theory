import Assumptions.Basic
import Mathlib.Probability.Decision.Risk.Defs

/-! # The theorem space: 4 quantities × 3 modalities

Every theorem of the library concerns one of four quantities (T1–T4) about the settings of a
region (`Assumptions.Region`), proved in one of three modalities (`upper`, `lower`, `universal`).
This file fixes the Lean quantities and modalities so that a theorem's classification can be read
off its statement.

| Quantity | Question | Lean |
| --- | --- | --- |
| T1 identifiability | does the data determine what must be learned? | `Identifiable` |
| T2 approximation | can the architecture represent it? | `approxError` |
| T3 optimization | does the algorithm fit the data? | `optError`, `TrainsTo` |
| T4 statistics | does the trained model perform on the population? | `excessTail`, `Generalizes`; lower: `minimaxExcess`, `informationLimit` |

| Modality | Meaning | Transfer between regions |
| --- | --- | --- |
| `upper` | the quantity is controlled on the region (a guarantee) | to every subregion (`Holds.mono`) |
| `lower` | no method of the class does better on the region (a limit) | to every larger family (`minimaxExcess_mono`) |
| `universal` | the quantity does not depend on the details of the region (`Universal`) | to every subregion |

Legacy names. The `Pillar` inductive and existing declaration names are kept unchanged: the former
T5 (`limits`) is the `lower` modality of T4 (`minimaxExcess`, `informationLimit`), and the former
T6 (`universality`) is the `universal` modality (`Universal`).

`excessRisk_le` is the bookkeeping that ties T2, T3 and T4 together: excess risk is at most
approximation + optimization + two generalization gaps. It is an identity, not an explanation;
the content is in bounding each term from the primitives of a region.

Direction of transfer. Transfer follows the modality. Results in the `upper` and `universal`
modalities are universal statements over a region, so they pass to every subregion (`Holds.mono`,
`Identifiable.mono`, `Universal.mono`). Results in the `lower` modality pass the other way: a
lower bound on a subregion (one hard instance) is a lower bound on every family that contains it
(`minimaxExcess_mono`).

The lower modality of T4 has nested benchmarks. `informationLimit` is Mathlib's minimax risk of a
statistical experiment over *all* estimators; `minimaxExcess R 𝒜` restricts to an algorithm class
`𝒜`, and is antitone in `𝒜` (`minimaxExcess_anti`): the information limit is below the
computational one, which is below the limit of a given architecture and optimizer.

Expected and minimax excess risks are `ℝ≥0∞`-valued (negative parts truncated), so that `⨆` and
`⨅` over unbounded families are the true suprema and infima, not junk values. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OpenTheory.Pillars

open Assumptions

/-- Legacy six-way tag kept for compatibility: T1–T4 are quantities, `limits` is the lower
modality of T4, and `universality` is the universal modality. -/
inductive Pillar
  | identifiability
  | approximation
  | training
  | statistics
  | limits
  | universality
  deriving DecidableEq, Repr

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- T1. On the region `R`, the law of the dataset determines `target`. -/
def Identifiable {α : Type*} (R : Region X Y O Θ U n) (target : Setting X Y O Θ U n → α) :
    Prop :=
  ∀ s ∈ R, ∀ s' ∈ R, s.sampling = s'.sampling → target s = target s'

/-- Universal modality. On the region `R`, the quantity `Q` varies by at most `ε`. -/
def Universal (R : Region X Y O Θ U n) (Q : Setting X Y O Θ U n → ℝ) (ε : ℝ) : Prop :=
  ∀ s ∈ R, ∀ s' ∈ R, |Q s - Q s'| ≤ ε

end OpenTheory.Pillars

namespace OpenTheory.Assumptions.Setting

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ} (s : Setting X Y O Θ U n)

/-- T2. Approximation error: best risk of the architecture minus Bayes risk. -/
def approxError [MeasurableSpace O] : ℝ := s.classRisk - s.bayesRisk

/-- T3. Optimization error of `θ` on the dataset `d`. -/
def optError (d : Fin n → X × Y) (θ : Θ) : ℝ := s.empRisk d θ - sInf (Set.range (s.empRisk d))

/-- Excess risk of the parameters `θ` over the Bayes risk. -/
def excessRisk [MeasurableSpace O] (θ : Θ) : ℝ := s.risk θ - s.bayesRisk

/-- Joint law of the dataset and of the parameters after `t` training steps. -/
def learningLaw [MeasurableSpace Θ] (t : ℕ) : Measure ((Fin n → X × Y) × Θ) :=
  s.sampling.bind fun d => (s.algorithm.paramLaw d t).map (Prod.mk d)

/-- T3. After `t` steps, the optimization error exceeds `ε` with probability at most `δ`. -/
def TrainsTo [MeasurableSpace Θ] (t : ℕ) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  s.learningLaw t {z | ε < s.optError z.1 z.2} ≤ δ

/-- T4. Tail of the excess risk after `t` steps. -/
def excessTail [MeasurableSpace O] [MeasurableSpace Θ] (t : ℕ) (r : ℝ) : ℝ≥0∞ :=
  s.learningLaw t {z | r < s.excessRisk z.2}

/-- T4. After `t` steps, the excess risk exceeds `ε` with probability at most `δ`. -/
def Generalizes [MeasurableSpace O] [MeasurableSpace Θ] (t : ℕ) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  s.excessTail t ε ≤ δ

/-- Expected excess risk after `t` steps (negative part truncated). -/
def expectedExcess [MeasurableSpace O] [MeasurableSpace Θ] (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (s.excessRisk z.2) ∂s.learningLaw t

/-- The exact split of the excess risk against any comparator `θ'`. -/
theorem excessRisk_eq_split [MeasurableSpace O] (d : Fin n → X × Y) (θ θ' : Θ) :
    s.excessRisk θ = (s.risk θ' - s.bayesRisk) + (s.empRisk d θ - s.empRisk d θ') +
      (s.risk θ - s.empRisk d θ) - (s.risk θ' - s.empRisk d θ') := by
  unfold excessRisk
  ring

/-- Approximation + optimization + generalization. If the comparator `θ'` is `η`-optimal in the
architecture, `θ` fits the data within `o` of it, and the two generalization gaps are at most
`g` and `g'`, then the excess risk of `θ` is at most `approxError + η + o + g + g'`. -/
theorem excessRisk_le [MeasurableSpace O] (d : Fin n → X × Y) (θ θ' : Θ) {η o g g' : ℝ}
    (hcomp : s.risk θ' ≤ s.classRisk + η) (hopt : s.empRisk d θ ≤ s.empRisk d θ' + o)
    (hgen : s.risk θ - s.empRisk d θ ≤ g) (hgen' : s.empRisk d θ' - s.risk θ' ≤ g') :
    s.excessRisk θ ≤ s.approxError + η + o + g + g' := by
  unfold excessRisk approxError
  linarith

end OpenTheory.Assumptions.Setting

namespace OpenTheory.Pillars

open Assumptions

variable {X Y O Θ U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
  {n : ℕ}

/-- T4, lower modality. Minimax expected excess risk over the region `R`, for the algorithms in `𝒜`. -/
def minimaxExcess [MeasurableSpace O] [MeasurableSpace Θ] (R : Region X Y O Θ U n)
    (𝒜 : Set (Algorithm (Fin n → X × Y) U Θ)) (t : ℕ) : ℝ≥0∞ :=
  ⨅ A ∈ 𝒜, ⨆ s ∈ R, (s.withAlgorithm A).expectedExcess t

/-- T4, lower modality (information-theoretic benchmark): Mathlib's minimax risk of the experiment
`P` (a kernel from a parameter `ϑ` of the family to the law of the data) over all estimators. -/
def informationLimit {Φ 𝓧 𝓨 : Type*} [MeasurableSpace Φ] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] (ℓ : Φ → 𝓨 → ℝ≥0∞) (P : Kernel Φ 𝓧) : ℝ≥0∞ :=
  ProbabilityTheory.minimaxRisk ℓ P

variable {R R' : Region X Y O Θ U n}

theorem Identifiable.mono {α : Type*} {target : Setting X Y O Θ U n → α}
    (h : Identifiable R' target) (hR : R ⊆ R') : Identifiable R target :=
  fun s hs s' hs' => h s (hR hs) s' (hR hs')

theorem Universal.mono {Q : Setting X Y O Θ U n → ℝ} {ε : ℝ} (h : Universal R' Q ε)
    (hR : R ⊆ R') : Universal R Q ε :=
  fun s hs s' hs' => h s (hR hs) s' (hR hs')

/-- A lower bound on a subregion is a lower bound on every region containing it. -/
theorem minimaxExcess_mono [MeasurableSpace O] [MeasurableSpace Θ]
    {𝒜 : Set (Algorithm (Fin n → X × Y) U Θ)} (t : ℕ) (hR : R ⊆ R') :
    minimaxExcess R 𝒜 t ≤ minimaxExcess R' 𝒜 t :=
  iInf₂_mono fun _ _ => biSup_mono fun _ hs => hR hs

/-- A smaller class of algorithms can only do worse in the worst case. -/
theorem minimaxExcess_anti [MeasurableSpace O] [MeasurableSpace Θ]
    {𝒜 𝒜' : Set (Algorithm (Fin n → X × Y) U Θ)} (t : ℕ) (h : 𝒜 ⊆ 𝒜') :
    minimaxExcess R 𝒜' t ≤ minimaxExcess R 𝒜 t :=
  biInf_mono h

end OpenTheory.Pillars
