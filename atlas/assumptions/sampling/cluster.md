+++
id = "cluster"
axis = "sampling"
family = "dependent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.ClusterSampled"]
reuses = ["Mathlib: Measure.pi, finProdFinEquiv"]
references = []
+++
# Sampling: Cluster

`k` independent clusters of `m` examples, each cluster drawn from a law `C` on `m`-tuples: examples of one cluster may depend on each other (users, documents, patients).
