+++
id = "diagonal-preconditioned"
axis = "algorithm"
family = "dynamics"
status = "planned"
lean = []
reuses = []
references = []
+++
# Algorithm: Diagonal preconditioning

Each step is `θ ← θ − η ⊙ g` with a per-coordinate step size `η`: sign descent and memoryless Adam are instances.
