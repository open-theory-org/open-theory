+++
id = "t5-two-point"
quantity = "T4"
modality = "lower"
status = "proved"
region = []
region_lean = "statement"
lean = ["OpenTheory.Regions.minimaxExcess_ge_of_sampling_eq", "OpenTheory.Regions.learningLaw_withAlgorithm_eq"]
blueprint = "thm:regions_t5_two_point"
references = [{ key = "lecam1973convergence", relation = "adapts" }, { key = "yu1997assouad", relation = "background" }]
+++
# T4 lower bound: Le Cam's two-point method, indistinguishable case

Two settings of a region with the same dataset law are one experiment for every learner. If
their excess risks sum to at least `Δ` at every parameter, every algorithm class (outputting
parameters with probability one) has minimax expected excess risk at least `Δ / 2` on the
region. This turns a failure of T1 with a separation into a T4 lower bound. Mathlib has no
two-point method; its `minimaxRisk` comes with the Bayes lower bound for estimators.
