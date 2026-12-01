+++
id = "gru"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.GRU", "OpenTheory.Grammar.Zoo.gru", "OpenTheory.Grammar.Zoo.gru_spec_eq", "OpenTheory.Grammar.Zoo.gruCell_eval"]
reuses = ["TorchLean: gruCellSpec, gruSequenceSpec"]
implies = [{ id = "activations-in", lean = "OpenTheory.Assumptions.Architecture.GRU.activationsInPack" }]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: GRU

Exactly the family of the GRU cell scanned over `T` steps. The cell is wired from its gates (concatenation, three `linear → sigmoid/tanh` gates, products, `1 - z`, a sum) and equals TorchLean's `gruCellSpec` (`gruCell_eval`); the scan equals `gruSequenceSpec` (`gru_spec_eq`).
