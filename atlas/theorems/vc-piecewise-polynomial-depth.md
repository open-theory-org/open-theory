+++
id = "vc-piecewise-polynomial-depth"
quantity = "T4"
modality = "upper"
status = "open"
region = ["iid", "zero-one", "deep-mlp"]
region_lean = "informal"
lean = []
references = [{ key = "telgarsky2021dlt", relation = "poses" }, { key = "bartlett2019vc", relation = "background" }]
+++
# T4 upper bound (open): the depth dependence of the VC dimension, piecewise-polynomial activations

For networks with `W` parameters and `L` layers, the VC dimension depends on depth according to the
activation: not at all for piecewise-constant, linearly for piecewise-linear (`Θ(W L log W)` up to
the log factor, Bartlett, Harvey, Liaw and Mehrabian 2019), and "no more than quadratic" for
piecewise-polynomial activations of degree at least 2, whose best upper bound grows with `L²` while
the best lower bound grows with `L`. Telgarsky's notes (Remark 17.9): "it's not known where the
looseness is". Through the VC theorem the upper bound is the generalization bound of empirical risk
minimization over these networks.

**Open:** whether the VC dimension of depth-`L` networks with piecewise-polynomial activations is
`O(W L log W)`, which would give the generalization gap `O(√(W L log W · log n / n))`, or
grows with `L²`.
