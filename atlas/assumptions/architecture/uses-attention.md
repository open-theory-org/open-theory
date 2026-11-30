+++
id = "uses-attention"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.UsesAttention", "OpenTheory.Assumptions.Architecture.UsesAttentionPack", "OpenTheory.Grammar.Arch.UsesAttention", "OpenTheory.Grammar.Ops.selfAttention", "OpenTheory.Grammar.Ops.crossAttention"]
reuses = ["TorchLean: MultiHeadAttention.forward, multiHeadCrossAttention"]
specializes = "architecture-is"
references = []
+++
# Architecture: Uses attention

The architecture is the given term `t`, which has a live self- or cross-attention atom. The MLP provably has none (`mlp_not_usesAttention`), and the cell of a zero-step scan is never live (`not_usesAttention_scan_zero`).
