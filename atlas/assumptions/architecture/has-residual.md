+++
id = "has-residual"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.HasResidual", "OpenTheory.Assumptions.Architecture.HasResidualPack", "OpenTheory.Grammar.Arch.HasResidual", "OpenTheory.Grammar.Arch.residual", "OpenTheory.Grammar.Arch.residualCtx"]
reuses = ["TorchLean: DAG.PrimOp.add"]
specializes = "architecture-is"
references = []
+++
# Architecture: Residual connection

The architecture is the given term `t`, which has a live residual block `x ↦ x + f x` (He et al. 2016) or `(x, m) ↦ x + f(x, m)`. Live: some output of `t` depends on it through the wiring, so a discarded branch does not count; semantic cancellations are not detected.
