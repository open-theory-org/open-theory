+++
id = "equivariant"
axis = "task"
family = "symmetry"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.Equivariant"]
reuses = []
implies = [{ id = "equivariant-hom", lean = "OpenTheory.Assumptions.Task.equivariant_iff_isEquivariantHom" }]
references = []
+++
# Task: Equivariant target

`f (g · x) = g · f x`: for Mathlib actions, a map `X →[M] Y`.
