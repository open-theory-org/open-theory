+++
id = "additive-noise"
axis = "task"
family = "noise"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.AdditiveNoise", "OpenTheory.RidgeRisk.LabelNoise"]
reuses = ["Mathlib: Measure.map"]
references = []
+++
# Task: Additive noise

The label is `f x + ξ`, `ξ` independent of `x`. `RidgeRisk.LabelNoise` is the centred, variance-bounded version of the ridge theorems.
