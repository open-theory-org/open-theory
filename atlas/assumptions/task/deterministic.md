+++
id = "deterministic"
axis = "task"
family = "noise"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.Deterministic"]
reuses = ["Mathlib: Measure.dirac"]
implies = [{ id = "kernel-invariant", lean = "OpenTheory.Assumptions.Task.Deterministic.kernelInvariant", with = ["invariant"] }, { id = "kernel-factors-through", lean = "OpenTheory.Assumptions.Task.Deterministic.kernelFactorsThrough", with = ["factors-through"] }, { id = "via-noise", lean = "OpenTheory.Assumptions.Task.ViaNoise.of_deterministic" }]
references = []
+++
# Task: Noiseless target

The label is `f x`.
