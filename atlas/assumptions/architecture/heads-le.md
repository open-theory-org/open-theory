+++
id = "heads-le"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.HeadsLE", "OpenTheory.Grammar.Arch.HeadsLE", "OpenTheory.Grammar.Atom.heads", "OpenTheory.Assumptions.Architecture.HeadsLEPack", "OpenTheory.Grammar.Arch.AnySub", "OpenTheory.Grammar.Arch.not_live_of_not_anySub"]
reuses = ["TorchLean: MultiHeadAttention.forward, multiHeadCrossAttention"]
specializes = "architecture-is"
references = []
+++
# Architecture: At most H attention heads

The architecture is the given term `t`, and every live self- or cross-attention atom of `t` has at most `H` heads (the head count is the `H` argument of the atom). Vacuous for a term without attention.
