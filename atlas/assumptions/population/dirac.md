+++
id = "dirac"
axis = "population"
family = "named"
status = "defined"
lean = ["OpenTheory.Assumptions.Population.Dirac"]
reuses = ["Mathlib: Measure.dirac"]
implies = [{ id = "finite-support", lean = "OpenTheory.Assumptions.Population.Dirac.finiteSupport" }, { id = "probability", lean = "OpenTheory.Assumptions.Population.Dirac.probability" }]
references = []
+++
# Population: Point mass

A single input.
