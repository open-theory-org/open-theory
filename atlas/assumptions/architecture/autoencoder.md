+++
id = "autoencoder"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Autoencoder", "OpenTheory.Grammar.Zoo.autoencoder", "OpenTheory.Grammar.Zoo.autoencoder_spec_eq"]
reuses = ["TorchLean: autoencoderForwardSpec"]
specializes = "architecture-exactly"
references = []
+++
# Architecture: Autoencoder

Exactly the family `Linear → activation → Linear`; equal to TorchLean's `autoencoderForwardSpec` (`autoencoder_spec_eq`).
