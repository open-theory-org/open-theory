+++
id = "temperature"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Temperature", "OpenTheory.Assumptions.Architecture.softmaxLaw"]
reuses = ["Mathlib: Measure.tilted, Measure.count"]
references = []
+++
# Decoding: Temperature sampling

The token is drawn from `softmax(logits / T)`: the counting measure on `V` exponentially tilted by `logits / T` (Mathlib `Measure.tilted`). `T = 1` is plain sampling from the model; greedy decoding is the limit `T → 0`.
