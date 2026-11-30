+++
id = "squared"
axis = "objective"
family = "form"
status = "defined"
lean = ["OpenTheory.Assumptions.Objective.Squared", "OpenTheory.squaredLoss"]
reuses = []
implies = [{ id = "nonneg", lean = "OpenTheory.Assumptions.Objective.Squared.nonneg" }]
references = []
+++
# Objective: Squared loss

`(o - y)²`.
