+++
id = "causal-attention"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.CausalAttention", "OpenTheory.Grammar.Arch.CausalAttention", "OpenTheory.Grammar.Atom.NonCausal", "OpenTheory.Assumptions.Architecture.CausalAttentionPack", "OpenTheory.Assumptions.Architecture.TransformerEncoder.causalAttention", "OpenTheory.Grammar.Zoo.encoder_causalAttention"]
reuses = ["TorchLean: Spec.causalMask"]
implies = [{ id = "uses-attention", lean = "OpenTheory.Assumptions.Architecture.CausalAttention.usesAttention" }]
specializes = "architecture-is"
references = []
+++
# Architecture: Causal attention

The architecture is the given term `t`, which uses attention, and every live self-attention atom of `t` carries TorchLean's causal mask `Spec.causalMask`: position `i` attends to the positions `j ≤ i`. A decoder-only Transformer is causal; the encoder is not. The Transformer encoder stack with the causal mask is causal (`TransformerEncoder.causalAttention`): the decoder-only Transformer of language models.
