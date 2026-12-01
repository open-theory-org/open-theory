+++
id = "beam-search"
axis = "architecture"
family = "decoding"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.BeamSearch", "OpenTheory.Assumptions.Architecture.BeamOutput", "OpenTheory.Assumptions.Architecture.IsBest", "OpenTheory.Assumptions.Architecture.extendAll"]
reuses = ["Mathlib: Finset"]
references = []
+++
# Decoding: Beam search

Given the model's score of every prefix (its log-likelihood), the sequence decoder keeps `B` best one-token extensions of its beam for `L` steps and outputs a best sequence of the final beam, with any tie-breaking. Width `B = 1` is greedy decoding of sequences.
