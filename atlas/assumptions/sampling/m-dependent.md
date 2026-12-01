+++
id = "m-dependent"
axis = "sampling"
family = "dependent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.MDependent"]
reuses = ["Mathlib: ProbabilityTheory.IndepFun"]
references = []
+++
# Sampling: m-dependent

For every `k`, the examples at positions `≤ k` are independent of those at positions `> k + m` (Mathlib `IndepFun`): dependence has range at most `m`.
