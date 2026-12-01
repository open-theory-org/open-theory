+++
id = "bridge-group-law"
kind = "tester"
axis = "task"
access = "queries"
primitives = ["group-law"]
against = []
hypotheses = ["inputs (ZMod p)², p ≥ 1, uniform population", "three independent batches of m uniform queries: additivity pairs, and shifts for each generator (1, 0) and (0, 1) with vote f(x + y) − f(y) = 1", "additivity test at threshold τ, generator tests at violation threshold 1/2 − t", "t ≥ 0 and τ + t ≤ 1/6", "a fixed noiseless target, chosen before the queries"]
status = "proved"
lean = ["OpenTheory.Bridge.LinearityZMod.modularAddition_complete", "OpenTheory.Bridge.LinearityZMod.modularAddition_sound", "OpenTheory.Bridge.modularAddition_localToGlobal_of_lt", "OpenTheory.Bridge.locate_modularAddition", "OpenTheory.Bridge.Demo.generatorCheck", "OpenTheory.Bridge.Demo.groupLawQueryLaw", "OpenTheory.Bridge.Demo.generator_accept_le", "OpenTheory.Bridge.Demo.locate_groupLaw"]
blueprint = "thm:w15-locate-group-law"
references = []
+++
# Tester: the exact modular-addition law from queries

Additivity alone locates the additive maps, not addition itself. Two generator tests with sampled
votes pin the law down: with probability at least `1 − exp(−2mt²)`, if all three tests accept then
the task is within `((3 − √5)/2)(τ + t)` of `(a, b) ↦ a + b`. Addition passes all three tests.
