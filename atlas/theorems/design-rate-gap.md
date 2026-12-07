+++
id = "design-rate-gap"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["design-based"]
region_lean = "informal"
lean = ["OpenTheory.DesignSampling.seedFrac_restrict", "OpenTheory.DesignSampling.rate_sound"]
references = [{ key = "clopper1934use", relation = "implements" }, { key = "luck2026certified", relation = "background" }]
+++
# T4 upper bound: rate gap between two committed pools

Two committed pools `A` and `B` sampled by disjoint blocks of one public random seed yield a
simultaneous two-sided interval for each pool rate, certifying `|rA − rB| ≤ ε` (demographic parity
difference) with failure fraction bounded by `(1 + NA/2^b)^nA (δA + δA') + (1 + NB/2^b)^nB (δB + δB')`.
