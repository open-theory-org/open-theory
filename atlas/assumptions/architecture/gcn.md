+++
id = "gcn"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.GCN", "OpenTheory.Grammar.Zoo.gcn2", "OpenTheory.Grammar.Zoo.gcn2_spec_eq", "OpenTheory.Grammar.Ops.gcnLayer"]
reuses = ["TorchLean: gcnLayerSpec, GCN2Spec.forward"]
specializes = "architecture-exactly"
references = []
+++
# Architecture: Graph convolutional network

Exactly the family `GCN → ReLU → GCN → mean over nodes`, each graph convolution wired from atoms (`A` and `W` as parameters on wires, two matrix products, a row broadcast of the bias, an addition); equal to TorchLean's `GCN2Spec.forward` (`gcn2_spec_eq`).
