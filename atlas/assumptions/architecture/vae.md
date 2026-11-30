+++
id = "vae"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.MlpVAE", "OpenTheory.Grammar.Zoo.reparameterize", "OpenTheory.Grammar.Zoo.vae", "OpenTheory.Grammar.Zoo.mlpVae", "OpenTheory.Grammar.Zoo.reparameterize_spec_eq", "OpenTheory.Grammar.Zoo.vae_spec_eq", "OpenTheory.Grammar.Zoo.mlpVae_spec_eq"]
reuses = ["TorchLean: Generative.Latent.reparameterizeDiag, Generative.VAE.forward"]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: Variational autoencoder (VAE)

Backbone-independent VAE forward pass `[x, ε] ↦ dec(μ(x) + exp(logvar(x)/2) * ε)` with explicit reparameterization noise `ε`, plus a two-layer ReLU MLP instantiation (`mlpVae`); proved equal to TorchLean's `Generative.Latent.reparameterizeDiag` and `Generative.VAE.forward`.
