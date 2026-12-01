+++
id = "ntk-conditioned"
axis = "joint"
family = "landscape"
status = "planned"
lean = []
reuses = []
spans = ["architecture", "algorithm", "sampling"]
references = []
+++
# Joint: Well-conditioned tangent kernel at initialization

The tangent kernel of the model at the initialization, evaluated on the training inputs, has least eigenvalue at least `λ > 0`: the condition of lazy (NTK) training analyses.
