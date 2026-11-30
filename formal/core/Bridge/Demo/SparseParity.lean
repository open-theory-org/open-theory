import Bridge.Demo.Chain
import Assumptions.Instances.Parity

/-! # Demo: the end-to-end chain for sparse parity

The first kernel-checked chain **data → certified region → theorem → guarantee**, on the inputs
`V = 𝔽₂^d` with the uniform population.

* **Data.** The task is an unknown noiseless target `f : 𝔽₂^d → 𝔽₂`. Two independent data
  sources: `m` uniform query pairs `(x, y)` on which `f` is evaluated (query access), and `n` IID
  labelled examples `(x, f x)`.
* **Certified region (bridge).** The BLR tester (`Bridge.linearityCheck`, local-to-global
  constant `1`, `Bridge.linearity_localToGlobal`) with threshold `τ`. If it accepts, the setting
  is in `Near (τ + t) {g | Task.IsAddHom g}` (the additive maps `𝔽₂^d → 𝔽₂`, i.e. all parities),
  except with probability `exp (-2 m t²)`.
* **Theorem (T4 on that region).** The architecture is the parity family
  `parity w x = ∑ i, w i * x i`, `w ∈ 𝔽₂^d`, which realizes every additive map
  (`realizes_parity`); the learner is any ERM over it under the `0-1` loss.
* **Guarantee** (`sparseParity_chain`). For a fixed setting and a threshold `τ` fixed in
  advance: Pr(the tester accepts **and** not [the setting is in `Near (τ + t)` of the parities
  and the ERM's population risk is at most `τ + t + 2 √((d log 2 + log (2/δ)) / (2 n))`]) is at
  most `max (exp (-2 m t²)) δ`. This is a joint event over queries and sample, not a
  probability conditional on acceptance. Choosing the first accepting threshold on a grid is
  `sparseParity_chain_adaptive` (`Bridge.Demo.Thresholds`).

Label noise is *not* a separate assumption. Take sparse parity and flip the labels on a fixed set
of inputs of mass `ε`. The result is a deterministic target at distance **at most** `ε` from the
parities (the clean parity is one of them), and `Near` measures that distance. Random (kernel) noise is not covered: the
task distance of `Assumptions.Near` is stated for noiseless tasks.

The sparse parity targets themselves are realized by `parity (indicator J)`
(`parity_indicator`), and the exact instance `Instances.Parity.region` is in the region `Near 0`
(`parity_mem_near`). -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning Finset
open scoped ENNReal

namespace OpenTheory.Bridge.Demo

open Assumptions

variable {d : ℕ}

/-- The parity architecture on `𝔽₂^d`: the parameter `w` computes `x ↦ ∑ i, w i * x i`. -/
def parity (w x : Fin d → ZMod 2) : ZMod 2 := ∑ i, w i * x i

theorem parity_isAddHom (w : Fin d → ZMod 2) : Task.IsAddHom (parity w) :=
  ⟨{ toFun := parity w
     map_zero' := by simp [parity]
     map_add' := fun x y => by simp [parity, mul_add, Finset.sum_add_distrib] }, rfl⟩

/-- Every additive map `𝔽₂^d → 𝔽₂` is a parity: `g x = ∑ i, g (eᵢ) * x i`. -/
theorem realizes_parity {g : (Fin d → ZMod 2) → ZMod 2} (hg : Task.IsAddHom g) :
    Architecture.Realizes (parity (d := d)) g := by
  obtain ⟨φ, rfl⟩ := hg
  refine ⟨fun i => φ (Pi.single i 1), funext fun x => ?_⟩
  have hx : x = ∑ i, (x i).val • (Pi.single i 1 : Fin d → ZMod 2) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  show ∑ i, φ (Pi.single i 1) * x i = φ x
  conv_rhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

/-- The sparse parity target on the bits `J` is the parity with weight vector `1_J`. -/
theorem parity_indicator (J : Finset (Fin d)) :
    parity (fun i => if i ∈ J then 1 else 0) = Instances.Parity.target d J := by
  funext x
  simp [parity, Instances.Parity.target, ite_mul, Finset.sum_ite_mem]

/-- `𝔽₂^d` has exponent two, as BLR requires. -/
theorem add_self_eq_zero (x : Fin d → ZMod 2) : x + x = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = a
  fin_cases a <;> decide

/-- The number of parameters of the parity architecture: `|𝔽₂^d| = 2^d`. -/
theorem card_params : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  simp [ZMod.card]

/-- The exact sparse parity instance is in the neighbourhood `Near 0` of the parities. -/
theorem parity_mem_near (J : Finset (Fin d)) {O Θ U : Type*} [MeasurableSpace U] {n : ℕ}
    {s : Setting (Fin d → ZMod 2) (ZMod 2) O Θ U n} (hs : s ∈ Instances.Parity.region d J O Θ U n) :
    s ∈ Near 0 {g : (Fin d → ZMod 2) → ZMod 2 | Task.IsAddHom g} := by
  obtain ⟨-, htask, -⟩ := hs
  exact taskIn_subset_near_zero ⟨_, Instances.Parity.target_isAddHom d J,
    htask ▸ Instances.Parity.task_deterministic d J⟩

/-- **The sparse parity chain.** Let `s` be a setting on `𝔽₂^d` with the uniform population, an
unknown noiseless task `f`, `n ≥ 1` IID examples, the parity architecture and the `0-1` loss,
and let `erm` be any empirical risk minimizer over the `2^d` parities. Draw `m` uniform query
pairs for the BLR tester with threshold `τ ≥ 0`, independently of the sample. For `t ≥ 0` and
`0 < δ ≤ 1`, the probability that the tester accepts **and** the conclusion

  `s ∈ Near (τ + t) {additive maps}` and
  `risk (erm S) ≤ τ + t + 2 √((d log 2 + log (2/δ)) / (2 n))`

fails is at most `max (exp (-2 m t²)) δ`. -/
theorem sparseParity_chain {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : Setting (Fin d → ZMod 2) (ZMod 2) (ZMod 2) (Fin d → ZMod 2) U n)
    (hP : Population.Uniform s.population) {f : (Fin d → ZMod 2) → ZMod 2}
    (hf : Task.Deterministic s.task f) (hS : Sampling.IID s.law s.sampling)
    (hmodel : s.model = parity) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (Fin d → ZMod 2) × ZMod 2) → (Fin d → ZMod 2))
    (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ((sampleLaw (uniformOn (Set.univ : Set ((Fin d → ZMod 2) × (Fin d → ZMod 2)))) m).prod
        s.sampling)
        {p | Accepts linearityCheck f τ p.1 ∧
          ¬ (s ∈ Near (ENNReal.ofReal (τ + t)) {g | Task.IsAddHom g} ∧
            s.risk (erm p.2) ≤
              τ + t + 2 * √((d * Real.log 2 + Real.log (2 / δ)) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  have : IsProbabilityMeasure s.population := hP.probability
  have hlog : Real.log (2 * ((Fintype.card (Fin d → ZMod 2) : ℕ) : ℝ) / δ) =
      d * Real.log 2 + Real.log (2 / δ) := by
    rw [card_params, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_div_assoc,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hL : rej (uniformOn Set.univ) linearityCheck f < ⊤ →
      distToSet s.population f {g | Task.IsAddHom g} ≤
        1 * rej (uniformOn Set.univ) linearityCheck f := fun _ => by
    rw [hP]
    exact linearity_localToGlobal add_self_eq_zero f
  have h := Chain.chain s hf hS hloss (fun θ => measurable_of_countable _)
    (R := {g | Task.IsAddHom g}) (Set.toFinite _) (fun g hg => hmodel ▸ realizes_parity hg)
    (Set.toFinite _).measurableSet ENNReal.one_ne_top hL erm herm hn hτ ht le_top hδ hδ1 m
  rw [← hlog]
  simpa only [one_mul, ENNReal.toReal_one] using h

end OpenTheory.Bridge.Demo
