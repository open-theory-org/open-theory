+++
id = "bridge-invariance"
kind = "local-to-global"
axis = "task"
access = "queries"
primitives = ["invariant", "invariant-law"]
check = "OpenTheory.Bridge.invarianceCheck"
query = "(x, g): x from the population, g uniform on the finite group G"
population = "any G-invariant population (Population.Invariant)"
constant = "1"
hypotheses = ["G finite, acting measurably", "labels countable with measurable singletons", "measurable target"]
status = "proved"
lean = ["OpenTheory.Bridge.Invariance.distToSet_le_rej", "OpenTheory.Bridge.Invariance.invariance_localToGlobal", "OpenTheory.Bridge.Invariance.locate_invariance"]
blueprint = "thm:bridge-invariance"
references = []
+++
# Local-to-global: invariance under a finite group, constant 1

Check `f (g • x) = f x`. The orbit-plurality target is invariant, and its distance to `f` is at most
the rejection rate. The invariance of the population is what lowers the constant from 2 to 1.
