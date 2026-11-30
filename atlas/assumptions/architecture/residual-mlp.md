+++
id = "residual-mlp"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.ResidualMLP", "OpenTheory.Grammar.Zoo.residualMlp", "OpenTheory.Grammar.Zoo.residualMlp_spec_eq"]
reuses = ["TorchLean: Examples.mlpForward, DAG.PrimOp.add"]
implies = [{ id = "has-residual", lean = "OpenTheory.Assumptions.Architecture.ResidualMLP.hasResidual" }, { id = "piecewise-affine", lean = "OpenTheory.Assumptions.Architecture.ResidualMLP.piecewiseAffine" }]
specializes = "architecture-exactly"
references = []
+++
# Architecture: Residual MLP block

Exactly the family `x ↦ x + MLP(x)`; equal to `x + mlpForward x` for every scalar backend (`residualMlp_spec_eq`), and over `ℝ` to this repository's `OpenTheory.Torch.MLP.residual` (`residualMlp_torch_eq`).
