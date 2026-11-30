+++
id = "architecture-is"
axis = "architecture"
family = "grammar"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.ArchitectureIs", "OpenTheory.Grammar.Arch", "OpenTheory.Grammar.Atom", "OpenTheory.Grammar.Arch.eval", "OpenTheory.Grammar.Arch.apply"]
reuses = ["TorchLean: GraphSpec Primitive and DAG.PrimOp semantics, TensorPack, Spec layers"]
references = []
+++
# Architecture: Every network is a grammar term

`f_θ = t.apply (decode θ)` for a term `t` of the model grammar `Grammar.Arch`: atoms from a closed set (`Grammar.Atom`: GraphSpec primitives, GraphSpec DAG primitives and named TorchLean `Spec` functions, each with exactly that function as meaning) composed with `seq`, `par`, `copy`, `drop`, `swap`, a closed set of parameter reindexings and `scan`. This is an inclusion: every network is an instance of `t`, but not every instance need be reached, so it also holds for `Θ = Empty` or a constant model. Statements about the whole family of predictors (T2 approximation, T5 lower bounds) use `architecture-exactly`. Training statements (T3) need more: a surjective decoding preserves the predictors, not the gradients or the effect of an update in `Θ`, so transferring a training theorem needs conditions on the decoding and the update rule.
