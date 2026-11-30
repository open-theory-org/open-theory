import Bridge.Demo.Chain
import Bridge.Instances

/-! # Demo: the end-to-end chain for modular addition

The second instance of `Bridge.Chain.chain`, on the inputs `X = ℤ/p × ℤ/p` with the uniform
population: the family of the grokking experiments.

* **Certified region (bridge).** The additivity check `f x + f y = f (x + y)` on uniform pairs of
  inputs. BLR over a finite abelian group (`Bridge.LinearityZMod.blr`) gives local-to-global with
  constant `(3 - √5)/2` *below the rejection rate `1/6`*, in measure form
  `Bridge.localToGlobal_zmod_of_lt` (`Bridge.Instances`), for any finite abelian `G` and `A`.
* **Theorem (T4).** The architecture `pairLinear (a, b) x = a x₁ + b x₂` (`p²` parameters)
  realizes every additive map `(ℤ/p)² → ℤ/p` (`realizes_pairLinear`); the learner is an ERM
  under the `0-1` loss.
* **Guarantee** (`modularAddition_chain`). Assume `τ + t ≤ 1/6`, a fixed setting and a
  threshold fixed in advance. Then Pr(the tester accepts **and** not [the setting is in
  `Near ((3 - √5)/2 · (τ + t))` of the additive maps and the ERM's risk is at most
  `(3 - √5)/2 · (τ + t) + 2 √((2 log p + log (2/δ)) / (2 n))`]) is at most
  `max (exp (-2 m t²)) δ`. This is a joint event, not a probability conditional on acceptance.

**Sampling.** The theorem assumes IID training examples (`Sampling.IID`). The grokking protocol
and the atlas instance `Instances.ModularAddition.region` draw the training pairs *without
replacement*, which is not covered here.

**Group law versus additive.** The region located is "additive maps `(ℤ/p)² → ℤ/p`" (a finite
class of size `p²`), not "the group law": `(a, b) = (1, 1)` is the group law
(`pairLinear_one_one`). Identifying the group law needs the vote hypotheses
`1/2 < voteRate f (1, 0) 1` and `1/2 < voteRate f (0, 1) 1`
(`Bridge.modularAddition_localToGlobal_of_lt`). This chain does not use them. The sampled
version is in `Bridge.Demo.GroupLaw`:
* `locate_groupLaw` tests the two generator votes on their own queries;
* `modularAddition_chain_exact` bounds the distance from the ERM predictor to the group law,
  under the same joint-event bound `max (exp (-2 m t²)) δ`. -/

noncomputable section
open MeasureTheory ProbabilityTheory StatLean.StatisticalLearning Finset
open scoped ENNReal

namespace OpenTheory.Bridge.Demo

open Assumptions

/-! ## The modular addition chain -/

variable {p : ℕ} [NeZero p]

/-- The additive architecture on `(ℤ/p)²`: the parameter `(a, b)` computes `a x₁ + b x₂`. -/
def pairLinear (w x : ZMod p × ZMod p) : ZMod p := w.1 * x.1 + w.2 * x.2

/-- Every additive map `(ℤ/p)² → ℤ/p` is `x ↦ g (1, 0) x₁ + g (0, 1) x₂`. -/
theorem realizes_pairLinear {g : ZMod p × ZMod p → ZMod p} (hg : Task.IsAddHom g) :
    Architecture.Realizes (pairLinear (p := p)) g := by
  obtain ⟨φ, rfl⟩ := hg
  refine ⟨(φ (1, 0), φ (0, 1)), funext fun x => ?_⟩
  have ha : φ (x.1, 0) = x.1 * φ (1, 0) := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using φ.map_nsmul x.1.val (1, 0)
  have hb : φ (0, x.2) = x.2 * φ (0, 1) := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using φ.map_nsmul x.2.val (0, 1)
  have hx : φ x = φ (x.1, 0) + φ (0, x.2) := by
    rw [← map_add]
    simp
  rw [hx, ha, hb, pairLinear]
  ring

omit [NeZero p] in
/-- The group law is the parameter `(1, 1)`. -/
theorem pairLinear_one_one : pairLinear (p := p) (1, 1) = Instances.ModularAddition.target p := by
  funext x
  simp [pairLinear, Instances.ModularAddition.target]

/-- **The modular addition chain.** Let `s` be a setting on `(ℤ/p)²` with the uniform population,
an unknown noiseless task `f`, `n ≥ 1` IID examples, the architecture `pairLinear` and the `0-1`
loss, and let `erm` be any empirical risk minimizer over its `p²` parameters. Draw `m` uniform
query pairs for the additivity tester with threshold `τ ≥ 0`, independently of the sample. For
`t ≥ 0` with `τ + t ≤ 1/6` and `0 < δ ≤ 1`, the probability that the tester accepts **and** the
conclusion

  `s ∈ Near ((3 - √5)/2 · (τ + t)) {additive maps}` and
  `risk (erm S) ≤ (3 - √5)/2 · (τ + t) + 2 √((2 log p + log (2/δ)) / (2 n))`

fails is at most `max (exp (-2 m t²)) δ`. -/
theorem modularAddition_chain {U : Type*} [MeasurableSpace U] {n : ℕ}
    (s : Setting (ZMod p × ZMod p) (ZMod p) (ZMod p) (ZMod p × ZMod p) U n)
    (hP : Population.Uniform s.population) {f : ZMod p × ZMod p → ZMod p}
    (hf : Task.Deterministic s.task f) (hS : Sampling.IID s.law s.sampling)
    (hmodel : s.model = pairLinear) (hloss : Objective.ZeroOne s.loss)
    (erm : (Fin n → (ZMod p × ZMod p) × ZMod p) → ZMod p × ZMod p)
    (herm : ∀ S, IsERM Set.univ s.pointLoss S (erm S)) (hn : 1 ≤ n)
    {τ t δ : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hτt : τ + t ≤ 1 / 6) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (m : ℕ) :
    ((sampleLaw (uniformOn (Set.univ : Set ((ZMod p × ZMod p) × (ZMod p × ZMod p)))) m).prod
        s.sampling)
        {q | Accepts linearityCheck f τ q.1 ∧
          ¬ (s ∈ Near (ENNReal.ofReal ((3 - √5) / 2 * (τ + t))) {g | Task.IsAddHom g} ∧
            s.risk (erm q.2) ≤ (3 - √5) / 2 * (τ + t) +
              2 * √((2 * Real.log p + Real.log (2 / δ)) / (2 * n)))} ≤
      max (ENNReal.ofReal (Real.exp (-2 * m * t ^ 2))) (ENNReal.ofReal δ) := by
  have : IsProbabilityMeasure s.population := hP.probability
  have hκ : 0 ≤ (3 - √5) / 2 := by
    have : √5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hlog : Real.log (2 * ((Fintype.card (ZMod p × ZMod p) : ℕ) : ℝ) / δ) =
      2 * Real.log p + Real.log (2 / δ) := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, show (2 : ℝ) * (p * p) / δ = (p * p) * (2 / δ)
      by ring, Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hp.ne']
    ring
  have hL : rej (uniformOn Set.univ) linearityCheck f < ENNReal.ofReal (1 / 6) →
      distToSet s.population f {g | Task.IsAddHom g} ≤
        ENNReal.ofReal ((3 - √5) / 2) * rej (uniformOn Set.univ) linearityCheck f := fun h => by
    rw [hP]
    exact localToGlobal_zmod_of_lt f h
  have h := Chain.chain s hf hS hloss (fun θ => measurable_of_countable _)
    (R := {g | Task.IsAddHom g}) (Set.toFinite _) (fun g hg => hmodel ▸ realizes_pairLinear hg)
    (Set.toFinite _).measurableSet ENNReal.ofReal_ne_top hL erm herm hn hτ ht
    (ENNReal.ofReal_le_ofReal hτt) hδ hδ1 m
  rw [← hlog, ENNReal.ofReal_mul hκ]
  simpa only [ENNReal.toReal_ofReal hκ] using h

end OpenTheory.Bridge.Demo
