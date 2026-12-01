+++
id = "markov-steps"
axis = "sampling"
family = "chain"
status = "informal"
lean = ["OpenTheory.Assumptions.Canonical.Chain.Markov"]
reuses = ["Mathlib: Kernel.condKernel"]
references = []
+++
# Sampling: Each example depends on the previous one only

The dataset law is the law of a chain of kernels whose kernel for example `i` depends only on example `i - 1`. Unlike `markov-chain` (a trajectory of a Markov kernel over time) this is a property of the canonical chain. The Lean predicate is on the chain, not yet on the sampling law.
