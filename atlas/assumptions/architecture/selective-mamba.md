+++
id = "selective-mamba"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.SelectiveMamba", "OpenTheory.Grammar.Zoo.selectiveMambaStep", "OpenTheory.Grammar.Zoo.selectiveMambaWithHistory", "OpenTheory.Grammar.Zoo.selectiveMamba", "OpenTheory.Grammar.Zoo.selectiveMambaStep_spec_eq", "OpenTheory.Grammar.Zoo.selectiveMambaWithHistory_spec_eq", "OpenTheory.Grammar.Zoo.selectiveMamba_spec_eq"]
reuses = ["TorchLean: SelectiveMambaBlockSpec.stepWithConvolutionHistory, SelectiveMambaBlockSpec.runArrayWithHistory, SelectiveMambaBlockSpec.runArray"]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: Selective Mamba block

Full selective state-space Mamba block with content/gate projections, fixed-width causal depthwise convolution buffer, SiLU activations, token-dependent softplus discretization and input/output state projections, skip readout, and output projection; proved equal to TorchLean's `SelectiveMambaBlockSpec.runArray` and `runArrayWithHistory`. Atom granularity: the selective state update and readout are single TorchLean atoms (`selectiveStateStep`, `stateReadout`); the causal convolution is TorchLean's `causalDepthwiseConv` on a fixed-width history buffer.
