+++
id = "approx-erm-excess-risk"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bounded01", "countable-class"]
region_lean = "statement"
lean = ["OpenTheory.Regions.approxERM_excessRisk_tail"]
blueprint = "lem:statsmllib_approx_erm"
references = [{ key = "bartlett2002rademacher", relation = "background" }]
+++
# T4: Excess risk of an approximate empirical risk minimizer

Countable class, loss in [0, 1], IID sample. A rule that returns an `η`-approximate empirical risk
minimizer on every dataset, against any fixed comparator `θ⋆`: with probability at least `1 − δ`,
`risk(A d) − risk θ⋆ < 4 C(d) + 6 √(2 log(2/δ)/n) + η`, where `C(d)` bounds the empirical
Rademacher complexity of the loss class on `d`. The proof reuses StatsMLlib
`approxERM_excessRisk_tail_bound_pointwiseSeparable_of_sample_empirical_le_delta`.
