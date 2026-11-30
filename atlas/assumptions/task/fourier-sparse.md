+++
id = "fourier-sparse"
axis = "task"
family = "dictionary"
status = "defined"
lean = ["OpenTheory.Assumptions.Task.FourierSparse"]
reuses = ["Mathlib: AddChar"]
implies = [{ id = "sparse", lean = "OpenTheory.Assumptions.Task.FourierSparse.sparse" }]
references = []
+++
# Task: Fourier-sparse on a group

A combination of at most `k` characters.
