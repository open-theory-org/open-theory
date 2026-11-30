+++
id = "weight-tied"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.WeightTied", "OpenTheory.Assumptions.Architecture.WeightTiedPack", "OpenTheory.Grammar.Arch.WeightTied", "OpenTheory.Grammar.Arch.TiedAt", "OpenTheory.Grammar.ParamMap.SharesAt", "OpenTheory.Grammar.Arch.needParam", "OpenTheory.Grammar.Arch.tie", "OpenTheory.Grammar.Arch.iterate"]
reuses = []
specializes = "architecture-is"
references = []
+++
# Architecture: Weight tying

The architecture is the given term `t`, which has a live reparameterization reading one parameter tensor (with at least one scalar) in two slots that live outputs both need (`Arch.TiedAt`, `ParamMap.SharesAt`): `iterate` of a layer (`iterate_linear_weightTied`), `tie`, or a selection with a repeated tensor, provided both uses reach an output. A duplicate whose second use is discarded does not count (`deadDuplicate_not_weightTied`), and neither does a tie with no parameters.
