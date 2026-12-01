+++
id = "temperature"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Temperature", "OpenTheory.Assumptions.Architecture.softmaxLaw", "OpenTheory.Assumptions.Architecture.isProbabilityMeasure_softmaxLaw", "OpenTheory.Assumptions.Architecture.softmaxLaw_cond_singleton"]
reuses = ["Mathlib: Measure.tilted, Measure.count"]
implies = [{ id = "top-k", lean = "OpenTheory.Assumptions.Architecture.Temperature.topK" }, { id = "min-p", lean = "OpenTheory.Assumptions.Architecture.Temperature.minP" }, { id = "epsilon-sampling", lean = "OpenTheory.Assumptions.Architecture.Temperature.epsilonSampling" }]
references = []
+++
# Decoding: Temperature sampling

The token is drawn from `softmax(logits / T)`: the counting measure on `V` exponentially tilted by `logits / T` (Mathlib `Measure.tilted`). `T = 1` is plain sampling from the model; greedy decoding is the limit `T → 0`.
