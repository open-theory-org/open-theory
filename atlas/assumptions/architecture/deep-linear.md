+++
id = "deep-linear"
axis = "architecture"
family = "family"
status = "planned"
lean = []
reuses = []
references = []
+++
# Architecture: Deep linear network

`f_θ x = W_L ⋯ W_1 x`: a product of weight matrices with no activation. The function is linear in
`x`, but the parameterization is not, so the training landscape differs from `linear`.
