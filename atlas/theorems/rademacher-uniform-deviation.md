+++
id = "rademacher-uniform-deviation"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bounded01", "countable-class"]
region_lean = "statement"
lean = ["OpenTheory.Regions.rademacher_uniformDeviation_tail"]
blueprint = "lem:statsmllib_rademacher"
references = [{ key = "bartlett2002rademacher", relation = "background" }]
+++
# T4: Uniform deviation through Rademacher complexity

Countable class, loss in [0, 1], IID sample. If the empirical Rademacher complexity of the loss
class is at most `C` on every dataset, then with probability at least `1 − δ` every parameter has
`|empRisk − risk| < 2C + √(2 log(1/δ)/n)`. The proof reuses StatsMLlib
`uniform_deviation_tail_bound_countable_of_empirical_le_delta`.
