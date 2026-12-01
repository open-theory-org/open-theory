+++
id = "gated-mlp"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.GatedMLP", "OpenTheory.Grammar.Zoo.gatedMlp", "OpenTheory.Grammar.Zoo.gatedMlpParams", "OpenTheory.Grammar.Zoo.gatedMlp_activationsAre"]
reuses = ["TorchLean: GraphSpec Primitive.linear, Activation.Kind, DAG.PrimOp.mul"]
implies = [{ id = "activations-are", lean = "OpenTheory.Assumptions.Architecture.GatedMLP.activationsAre" }]
specializes = "architecture-exactly"
references = []
+++
# Architecture: Gated feed-forward block

Exactly the family `x ↦ W₂ (k(W₁ x + b₁) * (V x + c)) + b₂`, the product taken entrywise: GLU for the sigmoid, and ReGLU, GeGLU and SwiGLU for ReLU, GELU and SiLU (the feed-forward block of many current Transformers).
