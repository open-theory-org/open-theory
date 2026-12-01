+++
id = "greedy"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Greedy"]
reuses = ["Mathlib: Measure.dirac"]
references = []
+++
# Decoding: Greedy

The emitted token is a maximizer of the logits (a Dirac mass; any maximizer when there are ties).
