+++
id = "mamba"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Mamba", "OpenTheory.Grammar.Zoo.mamba", "OpenTheory.Grammar.Zoo.mamba_spec_eq"]
reuses = ["TorchLean: MambaBlockSpec.runArray"]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: Gated Mamba block

Exactly the family of the S4 core with a sigmoid gate on the readout; equal to TorchLean's `MambaBlockSpec.runArray` (`mamba_spec_eq`). The selective block is the separate primitive `selective-mamba`.
