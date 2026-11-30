+++
id = "uniform"
axis = "population"
family = "named"
status = "defined"
lean = ["OpenTheory.Assumptions.Population.Uniform"]
reuses = ["Mathlib: uniformOn"]
implies = [{ id = "probability", lean = "OpenTheory.Assumptions.Population.Uniform.probability" }, { id = "finite-support", lean = "OpenTheory.Assumptions.Population.Uniform.finiteSupport" }]
references = []
+++
# Population: Uniform on a finite space

Every input equally likely.
