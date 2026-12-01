+++
id = "epsilon-sampling"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.EpsilonSampling"]
reuses = ["Mathlib: Measure.tilted, ProbabilityTheory.cond"]
references = []
+++
# Decoding: Epsilon sampling

`softmax(logits / T)` conditioned on the tokens of probability at least `ε` (truncation at an absolute threshold).
