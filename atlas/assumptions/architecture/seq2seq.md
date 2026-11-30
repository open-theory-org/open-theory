+++
id = "seq2seq"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.Seq2Seq", "OpenTheory.Grammar.Zoo.seq2seqEncoder", "OpenTheory.Grammar.Zoo.seq2seqDecoder", "OpenTheory.Grammar.Zoo.seq2seq", "OpenTheory.Grammar.Zoo.seq2seqEncoder_spec_eq", "OpenTheory.Grammar.Zoo.seq2seqDecoder_spec_eq", "OpenTheory.Grammar.Zoo.seq2seq_spec_eq"]
reuses = ["TorchLean: Seq2SeqRNNEncoderSpec.forward, Seq2SeqDecoderSpec.forwardTeacherForcing, Seq2SeqSpec.forwardTrainingOneHot"]
specializes = "architecture-exactly-pack"
references = []
+++
# Architecture: Seq2Seq (RNN encoder–decoder)

RNN encoder–decoder with one-hot embedding projections, optional causal self-attention over decoder inputs, and a time-distributed linear output head (a stateless `scan` of GraphSpec's linear primitive: a map over the sequence, not a recurrence); proved equal to TorchLean's `Seq2SeqRNNEncoderSpec.forward`, `Seq2SeqDecoderSpec.forwardTeacherForcing`, and `Seq2SeqSpec.forwardTrainingOneHot`.
