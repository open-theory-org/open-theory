+++
id = "autoregressive"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Autoregressive", "OpenTheory.Assumptions.Architecture.rollout"]
reuses = ["Mathlib: Measure.bind, Fin.snoc"]
references = []
+++
# Decoding: Autoregressive generation

The model outputs `L` tokens one at a time: token `k` is drawn by the decoder `dec` from the network's logits given the input and the first `k` tokens (`rollout`, iterated `Measure.bind`). Any token decoder above can be the step.
