+++
id = "bounded-support"
axis = "population"
family = "property"
status = "defined"
lean = ["OpenTheory.Assumptions.Population.BoundedSupport", "OpenTheory.Sample"]
reuses = []
references = []
+++
# Population: Bounded inputs

`‖x‖ ≤ B` almost surely. `OpenTheory.Sample` bakes `B = 1` into its data type.
