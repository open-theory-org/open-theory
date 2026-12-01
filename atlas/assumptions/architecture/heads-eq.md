+++
id = "heads-eq"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.HeadsEq", "OpenTheory.Grammar.Arch.HeadsEq", "OpenTheory.Grammar.Arch.HeadsGE", "OpenTheory.Assumptions.Architecture.HeadsEqPack", "OpenTheory.Grammar.Zoo.encoder_headsEq", "OpenTheory.Grammar.Zoo.transformer_headsEq"]
reuses = ["TorchLean: MultiHeadAttention.forward, multiHeadCrossAttention"]
implies = [{ id = "heads-le", lean = "OpenTheory.Assumptions.Architecture.HeadsEq.headsLE" }, { id = "uses-attention", lean = "OpenTheory.Assumptions.Architecture.HeadsEq.usesAttention" }]
specializes = "architecture-is"
references = []
+++
# Architecture: Exactly H attention heads

The architecture is the given term `t`, which uses attention, and every live attention atom of `t` has exactly `H` heads.
