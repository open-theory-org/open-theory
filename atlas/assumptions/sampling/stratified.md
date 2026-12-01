+++
id = "stratified"
axis = "sampling"
family = "independent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.Stratified"]
reuses = ["Mathlib: ProbabilityTheory.cond, Measure.pi"]
implies = [{ id = "independent", lean = "OpenTheory.Assumptions.Sampling.Stratified.independent" }]
references = []
+++
# Sampling: Stratified

Example `i` is drawn from the example law conditioned on its stratum `A (stratum i)` (Mathlib `μ[|s]`), independently of the others: a fixed number of draws per stratum.
