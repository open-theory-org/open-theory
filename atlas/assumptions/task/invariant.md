+++
id = "invariant"
axis = "task"
family = "symmetry"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.Invariant"]
reuses = []
implies = [{ id = "respects", lean = "OpenTheory.Assumptions.Task.invariant_iff_respects" }, { id = "equivariant", lean = "OpenTheory.Assumptions.Task.invariant_iff_equivariant_id" }]
references = []
+++
# Task: Invariant target

`f (g · x) = f x`: respecting the orbit relation of the action.
