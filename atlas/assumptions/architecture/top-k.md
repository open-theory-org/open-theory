+++
id = "top-k"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.TopK", "OpenTheory.Assumptions.Architecture.IsTopSet"]
reuses = ["Mathlib: Measure.tilted, ProbabilityTheory.cond"]
references = []
+++
# Decoding: Top-k sampling

`softmax(logits / T)` conditioned on a set of `min k |V|` tokens of largest logit (Mathlib conditioning `μ[|s]`, which renormalizes).
