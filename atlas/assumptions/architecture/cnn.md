+++
id = "cnn"
axis = "architecture"
family = "family"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.CNN", "OpenTheory.Grammar.Zoo.cnn", "OpenTheory.Grammar.Zoo.cnn_spec_eq"]
reuses = ["TorchLean: GraphSpec Primitive.conv, maxPool, flatten, linear; TwoBlockCnn.Model.forward"]
specializes = "architecture-exactly"
references = []
+++
# Architecture: Convolutional network

Exactly the family `(Conv → ReLU → MaxPool)² → Flatten → Linear` at any spatial rank, from GraphSpec's primitives; equal to TorchLean's `TwoBlockCnn.Model.forward` (`cnn_spec_eq`).
