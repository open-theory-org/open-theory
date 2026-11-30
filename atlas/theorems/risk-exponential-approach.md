+++
id = "risk-exponential-approach"
pillar = "T3"
status = "proved"
region = ["gradient-flow", "two-layer"]
region_lean = "informal"
lean = ["OpenTheory.risk_exponential_approach"]
blueprint = "lem:risk_exponential"
references = []
+++
# T3: Exponential approach under a descent rate

Conditional: the descent rate is a hypothesis, not derived. The Lean statement takes a
`MuPScaling` argument but does not use it, so μP is not part of the region.
