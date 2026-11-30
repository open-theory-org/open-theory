+++
id = "recurrent"
axis = "architecture"
family = "feature"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Recurrent", "OpenTheory.Grammar.Arch.IsRecurrent", "OpenTheory.Grammar.Arch.eval_scan"]
reuses = ["TorchLean: Sequence.mapAccum"]
specializes = "architecture-is-pack"
references = []
+++
# Architecture: Recurrent

The architecture is the given multi-wire term `t`, which has a live scan over `T > 0` steps whose state carries at least one scalar. A scan with an empty state is a map over the sequence and is not recurrent (`not_isRecurrent_map`), and a zero-step scan runs no cell.
