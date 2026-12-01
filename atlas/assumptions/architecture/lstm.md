+++
id = "lstm"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.LSTM", "OpenTheory.Grammar.Zoo.lstm", "OpenTheory.Grammar.Zoo.lstm_spec_eq", "OpenTheory.Grammar.Zoo.lstmCell_eval"]
reuses = ["TorchLean: lstmCellSpec, lstmSequenceSpec"]
implies = [{ id = "activations-in", lean = "OpenTheory.Assumptions.Architecture.LSTM.activationsInPack" }]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: LSTM

Exactly the family of the LSTM cell scanned over `T` steps with state `(h, c)`. The cell is wired from its four gates, products, a sum and `tanh`, and equals TorchLean's `lstmCellSpec` (`lstmCell_eval`); the scan equals `lstmSequenceSpec`, final state and outputs (`lstm_spec_eq`).
