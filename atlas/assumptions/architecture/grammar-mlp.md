+++
id = "grammar-mlp"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.GrammarMLP", "OpenTheory.Grammar.Zoo.mlp", "OpenTheory.Grammar.Zoo.mlp_spec_eq"]
reuses = ["TorchLean: GraphSpec Primitive.linear, Examples.mlpForward"]
implies = [{ id = "torch-mlp", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.torchMLP" }, { id = "input-lipschitz", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.inputLipschitz" }, { id = "piecewise-affine", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.piecewiseAffine" }, { id = "deep-mlp", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.deepMLP" }, { id = "activations-are", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.activationsAre" }, { id = "depth-le", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.depthLE" }, { id = "width-le", lean = "OpenTheory.Assumptions.Architecture.GrammarMLP.widthLE" }]
specializes = "architecture-exactly"
references = []
+++
# Architecture: MLP (grammar term)

Exactly the family `Linear → ReLU → Linear` (GraphSpec's linear primitive); equal to TorchLean's `mlpForward` (`mlp_spec_eq`), depth 2, width `max d (max m o)`, no attention.
