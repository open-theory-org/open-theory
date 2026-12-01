+++
id = "bridge-symmetry"
kind = "local-to-global"
axis = "task"
access = "queries"
primitives = ["invariant", "invariant-law"]
check = "OpenTheory.Bridge.symmetryCheck"
query = "(x, s): x from the population, s uniform on Equiv.Perm ι; compare f (x ∘ s) with f x"
population = "any permutation-invariant population (IID coordinates, uniform)"
constant = "1"
hypotheses = ["ι finite", "labels countable with measurable singletons", "measurable target (every target when ι → R is discrete)"]
status = "proved"
lean = ["OpenTheory.Bridge.symmetry_distToSet_le_rej", "OpenTheory.Bridge.symmetry_localToGlobal", "OpenTheory.Bridge.locate_symmetry", "OpenTheory.Bridge.smulInvariantMeasure_domMulAct_perm_pi", "OpenTheory.Bridge.symmetryCheck_of_invariant"]
references = []
+++
# Local-to-global: coordinate symmetry, constant 1

The map `x ↦ x ∘ s` is Mathlib's action of the domain-action group `DomMulAct (Equiv.Perm ι)`. So the
invariance theorem (`bridge-invariance`) applies to it, with constant 1 under any
permutation-invariant population. IID product laws and the uniform law are permutation-invariant
(`smulInvariantMeasure_domMulAct_perm_pi`, `…_uniformOn`).
