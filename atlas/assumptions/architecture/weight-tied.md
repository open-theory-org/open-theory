+++
id = "weight-tied"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.WeightTied", "OpenTheory.Assumptions.Architecture.WeightTiedPack", "OpenTheory.Grammar.Arch.WeightTied", "OpenTheory.Grammar.ParamMap.Shares", "OpenTheory.Grammar.Arch.tie", "OpenTheory.Grammar.Arch.iterate"]
reuses = []
specializes = "architecture-is"
references = []
+++
# Architecture: Weight tying

The architecture is the given term `t`, which has a live reparameterization reading some parameter tensor with at least one scalar at least twice: `tie` and `iterate` (at least two repetitions) with nonempty parameters, or a selection with a repeated tensor. A tie with no parameters does not count.
