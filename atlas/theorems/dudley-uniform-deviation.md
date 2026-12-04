+++
id = "dudley-uniform-deviation"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bounded01", "countable-class"]
region_lean = "statement"
lean = ["OpenTheory.Regions.dudley_uniformDeviation_tail"]
blueprint = "lem:statsmllib_dudley"
references = [{ key = "dudley1967sizes", relation = "background" }]
+++
# T4: Uniform deviation through Dudley's entropy integral

Countable class, loss in [0, 1], IID sample. For a truncation `0 < α < 1/2`, with probability at
least `1 − δ` every parameter has `|empRisk − risk| < 2 D + 3 √(2 log(2/δ)/n)`, where
`D = 4α + 12/√n · ∫_α^{1/2} √(log N(ε)) dε` and `N(ε)` counts the `ε`-balls covering the loss class
and its negatives in the empirical metric of the dataset. The proof reuses StatsMLlib
`uniform_deviation_tail_bound_pointwiseSeparable_of_dudley_delta`.
