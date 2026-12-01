+++
id = "bootstrap"
axis = "sampling"
family = "finite"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.Bootstrap", "OpenTheory.Assumptions.Sampling.empirical"]
reuses = ["Mathlib: uniformOn, Measure.map", "StatLean: sampleLaw"]
implies = [{ id = "shifted", lean = "OpenTheory.Assumptions.Sampling.Bootstrap.shifted" }]
references = []
+++
# Sampling: Bootstrap

IID draws from the empirical law of a fixed pool of `m` examples: resampling with replacement.
