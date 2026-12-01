+++
id = "transformer-decoder"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.TransformerEncoderDecoder", "OpenTheory.Grammar.Zoo.decoderLayer", "OpenTheory.Grammar.Zoo.decoder", "OpenTheory.Grammar.Zoo.transformer", "OpenTheory.Grammar.Zoo.decoderLayer_spec_eq", "OpenTheory.Grammar.Zoo.decoder_spec_eq", "OpenTheory.Grammar.Zoo.transformer_spec_eq"]
reuses = ["TorchLean: multiHeadCrossAttention, TransformerDecoderLayer.forward, TransformerDecoder.forward, Transformer.forward"]
implies = [{ id = "heads-eq", lean = "OpenTheory.Assumptions.Architecture.TransformerEncoderDecoder.headsEqPack" }]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: Transformer decoder and encoder–decoder

Post-norm Transformer decoder layer (masked self-attention → layer norm → cross-attention to encoder memory with a residual `residualCtx` → layer norm → feed-forward → layer norm), `L`-layer decoder stack, and full encoder–decoder Transformer as grammar terms; proved equal to TorchLean's `TransformerDecoderLayer.forward`, `TransformerDecoder.forward`, and `Spec.Transformer.forward`. Attention and layer norm are single layer-level atoms.
