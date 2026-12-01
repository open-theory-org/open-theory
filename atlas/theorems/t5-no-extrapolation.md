+++
id = "t5-no-extrapolation"
quantity = "T4"
modality = "lower"
status = "proved"
region = ["shifted", "deterministic", "zero-one"]
region_lean = "statement"
lean = ["OpenTheory.Regions.minimaxExcess_ge_extrapolation"]
blueprint = "thm:regions_t5_extrapolation"
references = [{ key = "lecam1973convergence", relation = "adapts" }]
+++
# T4 lower bound: no learner extrapolates beyond the training inputs

Training inputs are drawn from `Q`, the risk is measured on the population `P`, tasks are
noiseless and the loss is `0-1`. Two targets that agree `Q`-almost everywhere produce the same data.
So every algorithm has expected excess risk at least `P{f₁ ≠ f₂} / 2` on one of them. With
`Q = P` the bound vanishes, as it should.
