+++
id = "finite-class-deviation"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bounded01", "finite-class"]
region_lean = "statement"
lean = ["OpenTheory.Regions.uniformDeviation_le", "OpenTheory.Population.finiteClass_deviation_le"]
blueprint = "lem:reuse_finite_class"
references = [{ key = "hoeffding1963probability", relation = "implements" }]
+++
# T4: Uniform deviation for a finite class

Hoeffding and a union bound, through StatLean. On a setting (`Regions.uniformDeviation_le`): IID
data, a loss in `[0, 1]` and a finite architecture give `|empRisk − risk| ≤ ε` for every parameter,
except with probability `2 |Θ| exp(−2nε²)`.
