+++
id = "activations-are"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.ActivationsAre", "OpenTheory.Grammar.Arch.ActivationsAre", "OpenTheory.Assumptions.Architecture.ActivationsArePack"]
reuses = ["TorchLean: Activation.Kind"]
implies = [{ id = "uses-activation", lean = "OpenTheory.Assumptions.Architecture.ActivationsAre.usesActivation" }, { id = "activations-in", lean = "OpenTheory.Assumptions.Architecture.ActivationsAre.activationsIn" }]
specializes = "architecture-is"
references = []
+++
# Architecture: Every activation is k

The architecture is the given term `t`, which uses the activation `k` and no other: a ReLU network, a GELU network. The gates of a GRU or an LSTM count as activations, so these use sigmoid and tanh.
