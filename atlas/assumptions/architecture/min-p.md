+++
id = "min-p"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.MinP"]
reuses = ["Mathlib: Measure.tilted, ProbabilityTheory.cond"]
references = []
+++
# Decoding: Min-p sampling

`softmax(logits / T)` conditioned on the tokens whose probability is at least `p` times the largest probability.
