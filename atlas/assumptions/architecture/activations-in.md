+++
id = "activations-in"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.ActivationsIn", "OpenTheory.Assumptions.Architecture.ActivationsInPack", "OpenTheory.Grammar.Arch.ActivationsIn", "OpenTheory.Grammar.Arch.IsActivationOutsideNode"]
reuses = ["TorchLean: Activation.Kind"]
specializes = "architecture-is"
references = []
+++
# Architecture: Every activation is in a set

The architecture is the given term `t`, and every live activation atom of `t` is of a kind in the list `ks`. A GRU and an LSTM use only sigmoid and tanh (`GRU.activationsInPack`, `LSTM.activationsInPack`).
