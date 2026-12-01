+++
id = "ignores-past"
axis = "sampling"
family = "chain"
status = "informal"
lean = ["OpenTheory.Assumptions.Canonical.Chain.IgnoresPast"]
reuses = ["Mathlib: Kernel.condKernel"]
references = []
+++
# Sampling: Each example ignores the past

The dataset law is the law of a chain of kernels (its canonical form) whose kernel for example `i` does not depend on the examples before it. The Lean predicate is on the chain, not yet on the sampling law.
