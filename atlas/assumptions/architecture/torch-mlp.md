+++
id = "torch-mlp"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.TorchMLP", "OpenTheory.Torch.MLP"]
reuses = ["TorchLean: LinearSpec, reluSpec"]
implies = [{ id = "input-lipschitz", lean = "OpenTheory.Assumptions.Architecture.TorchMLP.inputLipschitz" }, { id = "positively-homogeneous", lean = "OpenTheory.Grammar.Properties.grammarMlp_positivelyHomogeneous", with = ["bias-free"] }]
anchors = ["lem:reuse_mlp"]
references = []
+++
# Architecture: TorchLean MLP

Every network is a two-layer ReLU MLP in TorchLean semantics (inclusion: equivalent to `ArchitectureIs (Zoo.mlp d m o)` by `torchMLP_iff_architectureIs_mlp`; the exact family is `grammar-mlp`).
