+++
id = "deep-mlp"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.DeepMLP", "OpenTheory.Grammar.Zoo.deepMlp", "OpenTheory.Grammar.Zoo.deepMlpParams", "OpenTheory.Grammar.Zoo.deepMlp_relu_single", "OpenTheory.Grammar.Zoo.deepMlp_activationsAre"]
reuses = ["TorchLean: GraphSpec Primitive.linear, Activation.Kind"]
implies = [{ id = "activations-are", lean = "OpenTheory.Assumptions.Architecture.DeepMLP.activationsAre" }]
specializes = "architecture-exactly"
references = []
+++
# Architecture: MLP of any depth

Exactly the family `Linear(d, h₁) → k → Linear(h₁, h₂) → k → … → Linear(hₗ, o)` with hidden widths `hs = [h₁, …, hₗ]` and activation `k`, any depth. With ReLU and one hidden layer it is the two-layer MLP of the zoo (`deepMlp_relu_single`, so `grammar-mlp` implies it).
