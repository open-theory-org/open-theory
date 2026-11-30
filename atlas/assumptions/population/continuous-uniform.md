+++
id = "continuous-uniform"
axis = "population"
family = "named"
status = "defined"
lean = ["OpenTheory.Assumptions.Population.ContinuousUniform"]
reuses = ["Mathlib: cond"]
implies = [{ id = "conditioned", lean = "OpenTheory.Assumptions.Population.continuousUniform_iff_conditioned" }]
references = []
+++
# Population: Uniform on a set

A reference measure (Lebesgue) normalized on a set.
