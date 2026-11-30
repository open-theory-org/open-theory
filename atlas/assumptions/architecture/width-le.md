+++
id = "width-le"
axis = "architecture"
family = "capacity"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.WidthLE", "OpenTheory.Assumptions.Architecture.WidthLEPack", "OpenTheory.Grammar.Arch.width"]
reuses = []
specializes = "architecture-is"
references = []
+++
# Architecture: Width at most w

The architecture is the given term `t`, no stage of which carries more than `w` scalars on its wires. Intermediate tensors inside a layer-level atom (for example the attention scores) are not wires and are not counted. `WidthLEPack` is the multi-wire version.
