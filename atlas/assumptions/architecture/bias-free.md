+++
id = "bias-free"
axis = "architecture"
family = "regularity"
status = "planned"
lean = []
reuses = []
references = []
+++
# Architecture: No biases

Every layer's bias is zero, so each linear layer is linear rather than affine: with ReLU (or any
positively homogeneous activation) the network is positively homogeneous in its input.
