+++
id = "gradient-descent"
axis = "algorithm"
family = "dynamics"
status = "defined"
lean = ["OpenTheory.Assumptions.Algorithm.GradientDescent"]
reuses = ["TorchLean: Optim.GD.step"]
implies = [{ id = "deterministic-dynamics", lean = "OpenTheory.Assumptions.Algorithm.GradientDescent.deterministic" }]
references = []
+++
# Algorithm: Gradient descent

Full-batch GD.
