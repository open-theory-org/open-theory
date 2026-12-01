+++
id = "convex-in-params"
axis = "architecture"
family = "regularity"
status = "planned"
lean = []
reuses = []
references = []
+++
# Architecture: Convex in the parameters

For every input `x`, `θ ↦ f_θ x` is convex. With the identity loss (or a convex nondecreasing one) this is stochastic convex optimization: the risk is convex in `θ`. A linear predictor is the main instance.
