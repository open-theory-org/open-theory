+++
id = "zero-one"
axis = "objective"
family = "form"
status = "defined"
lean = ["OpenTheory.Assumptions.Objective.ZeroOne"]
reuses = ["StatLean: zeroOneLoss"]
implies = [{ id = "bounded01", lean = "OpenTheory.Assumptions.Objective.ZeroOne.bounded01" }]
references = []
+++
# Objective: Zero-one loss

`0` if correct, `1` otherwise.
