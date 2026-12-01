+++
id = "top-p"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.TopP", "OpenTheory.Assumptions.Architecture.IsTopSet"]
reuses = ["Mathlib: Measure.tilted, ProbabilityTheory.cond"]
references = []
+++
# Decoding: Nucleus (top-p) sampling

`softmax(logits / T)` conditioned on a smallest set of tokens of largest logit whose probability is at least `p`.
