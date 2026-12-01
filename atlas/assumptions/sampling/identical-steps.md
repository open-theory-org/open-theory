+++
id = "identical-steps"
axis = "sampling"
family = "chain"
status = "informal"
lean = ["OpenTheory.Assumptions.Canonical.Chain.IdenticalSteps"]
reuses = ["Mathlib: Kernel.condKernel"]
references = []
+++
# Sampling: Identical steps

The dataset law is the law of a chain of kernels whose steps all have the same law: with ignoring the past, this is IID sampling (`exists_iid_of_chain`). The Lean predicate is on the chain, not yet on the sampling law.
