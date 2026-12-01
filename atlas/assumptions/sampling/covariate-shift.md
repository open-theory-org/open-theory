+++
id = "covariate-shift"
axis = "sampling"
family = "corrupted"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.CovariateShift"]
reuses = ["Mathlib: Measure.compProd"]
implies = [{ id = "shifted", lean = "OpenTheory.Assumptions.Sampling.CovariateShift.shifted" }]
references = []
+++
# Sampling: Covariate shift

IID examples whose inputs follow a law `Q` other than the population, labelled by the task `κ`: the inputs move, the labelling rule does not.
