+++
id = "depth-le"
axis = "architecture"
family = "capacity"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.DepthLE", "OpenTheory.Assumptions.Architecture.DepthLEPack", "OpenTheory.Grammar.Arch.depth"]
reuses = []
specializes = "architecture-is"
references = []
+++
# Architecture: Depth at most k

The architecture is the given term `t`, which has at most `k` parametrized atoms on its longest path; a scan with a state counts its `T` unrolled steps, a stateless scan (a map over the sequence) counts its cell once. Depth is a property of the term and of the atom granularity: layer-level atoms (self- and cross-attention, layer norm, the selective-SSM update and readout) count one each, while GRU, LSTM, GCN and S4 cells are wired from linear maps, products and activations. `DepthLEPack` is the multi-wire version.
