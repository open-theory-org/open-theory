+++
id = "transformer"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.TransformerEncoder", "OpenTheory.Grammar.Zoo.encoder", "OpenTheory.Grammar.Zoo.encoderLayer", "OpenTheory.Grammar.Zoo.encoder_spec_eq", "OpenTheory.Grammar.Zoo.encoderLayer_spec_eq", "OpenTheory.Grammar.Zoo.encoderLayer_eq_forward", "OpenTheory.Transformer.Config"]
reuses = ["TorchLean: MultiHeadAttention.forward, layerNorm, TransformerEncoderLayer.forward, TransformerEncoder.forward"]
implies = [{ id = "heads-eq", lean = "OpenTheory.Assumptions.Architecture.TransformerEncoder.headsEq" }, { id = "activations-are", lean = "OpenTheory.Assumptions.Architecture.TransformerEncoder.activationsAre" }]
specializes = "architecture-exactly"
references = []
+++
# Architecture: Transformer encoder

Exactly the family of a stack of post-norm encoder layers, `residual(attention) → layer norm → residual(feed-forward) → layer norm`; equal to TorchLean's `TransformerEncoder.forward` (`encoder_spec_eq`) and, per layer, to `TransformerEncoderLayer.forward` (`encoderLayer_spec_eq`). Over `ℝ`, each layer also equals this repository's masked layer `OpenTheory.Transformer.forward` (`encoderLayer_eq_forward`; not TorchLean's encoder–decoder `Spec.Transformer.forward`), so the causal layer is the same term with the causal mask. Atom granularity: multi-head attention and layer norm are single layer-level atoms; the feed-forward block is wired from matrix products, a broadcast bias, additions and ReLU.
