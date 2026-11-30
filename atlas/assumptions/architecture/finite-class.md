+++
id = "finite-class"
axis = "architecture"
family = "capacity"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.FiniteClass"]
reuses = ["Mathlib: Finite"]
implies = [{ id = "countable-class", lean = "OpenTheory.Assumptions.Architecture.FiniteClass.countableClass" }]
references = []
+++
# Architecture: Finite class

Finitely many parameters, so a finite hypothesis class indexed by `Θ`. Finite-class bounds count
`Nat.card Θ`.
