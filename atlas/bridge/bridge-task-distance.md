+++
id = "bridge-task-distance"
kind = "distance"
axis = "task"
population = "the setting's own population"
hypotheses = ["noiseless tasks (Task.Deterministic): the pinned Mathlib has no total-variation distance between kernels"]
status = "proved"
lean = ["OpenTheory.Assumptions.taskDist", "OpenTheory.Assumptions.distToSet", "OpenTheory.Assumptions.TaskIn", "OpenTheory.Assumptions.Near", "OpenTheory.Assumptions.taskDist_triangle", "OpenTheory.Assumptions.distToSet_le_add", "OpenTheory.Assumptions.taskIn_subset_near", "OpenTheory.Assumptions.near_top", "OpenTheory.Assumptions.Near.nonempty"]
blueprint = "def:bridge-near"
references = []
+++
# Distance: disagreement of targets, and task neighbourhoods

`taskDist P f g = P {f ≠ g}`, `distToSet P f T = ⨅ g ∈ T, taskDist P f g`; `Near ε T` is the region
of settings whose noiseless target is within `ε` of `T` under their own population.

Conventions: the infimum need not be attained (a setting of `Near ε T` has a target of `T` within
every `ε' > ε`), and `Near ∞ T` contains every noiseless setting, even for an empty `T`; for finite
`ε`, membership forces `T` nonempty.
