+++
id = "rnn"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.RNN", "OpenTheory.Grammar.Zoo.rnn", "OpenTheory.Grammar.Zoo.rnn_spec_eq"]
reuses = ["TorchLean: rnnSequenceSpec"]
implies = [{ id = "recurrent", lean = "OpenTheory.Assumptions.Architecture.RNN.recurrent" }, { id = "activations-are", lean = "OpenTheory.Assumptions.Architecture.RNN.activationsArePack" }]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: Elman RNN

Exactly the family of the cell `concat → linear → tanh` scanned over `T` steps; equal to TorchLean's `rnnSequenceSpec` for every initial state (`rnn_spec_eq`). It is recurrent only when `T > 0` and the hidden size `h > 0` (`RNN.recurrent` takes both as hypotheses); the implication to `recurrent` holds under these two conditions.
