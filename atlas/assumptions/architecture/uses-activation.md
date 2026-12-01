+++
id = "uses-activation"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.UsesActivation", "OpenTheory.Grammar.Arch.UsesActivation", "OpenTheory.Grammar.Atom.activation", "OpenTheory.Assumptions.Architecture.UsesActivationPack"]
reuses = ["TorchLean: Activation.Kind"]
specializes = "architecture-is"
references = []
+++
# Architecture: Uses the activation k

The architecture is the given term `t`, which has a live activation atom of kind `k` (ReLU, GELU, SiLU, tanh or sigmoid, TorchLean's `Activation.Kind`).
