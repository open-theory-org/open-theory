+++
id = "depth-le"
axis = "architecture"
family = "capacity"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.DepthLE", "OpenTheory.Assumptions.Architecture.DepthLEPack", "OpenTheory.Grammar.Arch.depth", "OpenTheory.Grammar.Arch.depthOut"]
reuses = []
specializes = "architecture-is"
references = []
+++
# Architecture: Depth at most k

The architecture is the given term `t`, whose depth is at most `k`. Depth is computed per wire (`Arch.depthOut`): each wire carries the largest number of parametrized operations on a path reaching it; an atom with parameters, or consuming a parameter put on a wire by `param`, adds one; activations, sums and wiring add zero. So depth does not depend on where weights are loaded, and two layers on separate wires do not add up (`depth_parallel_linear`, `depth_scaleBy_twice`). A scan over `T > 0` steps adds `T` times the depth of its cell (once if it has no state: a map over the sequence); a zero-step scan runs no cell and adds nothing. Depth also depends on atom granularity: layer-level atoms (self- and cross-attention, layer norm, the selective-SSM update and readout) count one each, while GRU, LSTM, GCN and S4 cells are wired from linear maps, products and activations. `DepthLEPack` is the multi-wire version.
