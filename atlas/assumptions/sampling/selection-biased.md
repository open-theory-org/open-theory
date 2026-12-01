+++
id = "selection-biased"
axis = "sampling"
family = "corrupted"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.SelectionBiased"]
reuses = ["Mathlib: Measure.withDensity, lintegral"]
implies = [{ id = "shifted", lean = "OpenTheory.Assumptions.Sampling.SelectionBiased.shifted" }]
references = []
+++
# Sampling: Selection bias

IID draws from the example law reweighted by the probability `sel z` that the example `z` is kept and normalized: missing data, not at random when `sel` depends on the label.
