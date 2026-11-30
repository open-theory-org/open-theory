+++
id = "architecture-exactly"
axis = "architecture"
family = "grammar"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.ArchitectureExactly", "OpenTheory.Assumptions.Architecture.architectureExactly_self"]
reuses = []
implies = [{ id = "architecture-is", lean = "OpenTheory.Assumptions.Architecture.ArchitectureExactly.architectureIs" }]
references = []
+++
# Architecture: Architecture is exactly a grammar term

`f_θ = t.apply (decode θ)` with `decode` onto the parameters of `t`: `θ ↦ f_θ` is the whole family of the term `t`. The named families of the zoo are exact.
