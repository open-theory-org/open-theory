+++
id = "single-head"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.SingleHead", "OpenTheory.Assumptions.Architecture.SingleHeadPack"]
reuses = ["TorchLean: MultiHeadAttention.forward"]
implies = [{ id = "heads-eq", lean = "OpenTheory.Assumptions.Architecture.SingleHead.headsEq" }]
specializes = "heads-eq"
references = []
+++
# Architecture: Single-head attention

`HeadsEq 1`: the term uses attention and every live attention atom has one head.
