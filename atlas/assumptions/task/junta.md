+++
id = "junta"
axis = "task"
family = "dependence"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.Junta"]
reuses = []
implies = [{ id = "respects", lean = "OpenTheory.Assumptions.Task.junta_iff_respects" }, { id = "factors-through", lean = "OpenTheory.Assumptions.Task.Junta.factorsThrough" }]
references = []
+++
# Task: Junta (sparse dependence)

`f` depends only on the coordinates in `J`.
