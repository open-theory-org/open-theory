+++
id = "via-noise"
axis = "task"
family = "noise"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.ViaNoise"]
reuses = ["Mathlib: Kernel.exists_measurable_map_eq_unitInterval"]
references = []
+++
# Task: Structure on the noise map

The generator for structure on how labels are drawn: the task kernel is the push-forward of the
uniform law on `[0, 1]` through a measurable noise map `g : X → [0, 1] → Y` satisfying a predicate
`P`. By the canonical form of a task every kernel into a standard Borel space has such a map, so
any condition on `g` is a task primitive.
