+++
id = "design-rate-ratio"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["design-based"]
region_lean = "statement"
lean = ["OpenTheory.RateGap.ratio_sound", "OpenTheory.ratio_sound_design"]
references = [{ key = "clopper1934use", relation = "implements" }, { key = "luck2026certified", relation = "background" }]
+++
# T4 upper bound: rate ratio between two committed pools

Two committed pools `A` and `B` sampled by disjoint blocks of one public random seed certify
`c · rB ≤ rA` (e.g. the four-fifths rule `c = 4/5`) whenever `c · pB ≤ 1 − qA`, with the same
explicit failure fraction bound as `design-rate-gap`. `ratio_sound_design` states the target
directly on `DesignSampling.uniformPool`.
