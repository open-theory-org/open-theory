+++
id = "decoded-by"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.DecodedBy"]
reuses = ["Mathlib: Measure"]
references = []
+++
# Decoding: The output law is a decoder of the logits

The network computes logits over a finite vocabulary `V`; the model's output is the law `dec (logits θ x)` of the emitted token, for a decoder `dec` from logits to laws on `V`. The decoding primitives below constrain `dec`.
