+++
id = "factors-through"
axis = "task"
family = "dependence"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.FactorsThrough"]
reuses = []
implies = [{ id = "respects", lean = "OpenTheory.Assumptions.Task.factorsThrough_iff_respects" }, { id = "composed-of", lean = "OpenTheory.Assumptions.Task.factorsThrough_iff_composedOf" }]
references = []
+++
# Task: Factorization through a feature

`f = g ∘ h` for a given feature map `h`: respecting the kernel of `h`.
