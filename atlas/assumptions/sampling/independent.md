+++
id = "independent"
axis = "sampling"
family = "independent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.Independent"]
reuses = ["Mathlib: Measure.pi"]
implies = [{ id = "ignores-past", lean = "OpenTheory.Assumptions.Canonical.independent_iff_chainLaw" }]
references = []
+++
# Sampling: Independent, not identical

Example `i` from its own law: stratified or heterogeneous data.
