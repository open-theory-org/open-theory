+++
id = "group-law"
axis = "task"
family = "algebra"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.GroupLaw"]
reuses = []
implies = [{ id = "add-hom", lean = "OpenTheory.Assumptions.Task.GroupLaw.isAddHom" }]
references = []
+++
# Task: Group law

The target is `(a, b) ↦ a + b`: modular addition and its relatives. In a commutative group it is an additive morphism.
