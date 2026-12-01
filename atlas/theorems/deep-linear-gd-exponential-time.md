+++
id = "deep-linear-gd-exponential-time"
quantity = "T3"
modality = "lower"
status = "published"
region = ["gradient-descent", "init-law", "deep-linear", "width-le", "squared"]
region_lean = "informal"
lean = []
references = [{ key = "shamir2019exponential", relation = "proves" }]
+++
# T3 lower bound: gradient descent on deep linear networks can take exponential time

Shamir (COLT 2019) studies gradient descent on objectives `f(w₁ w₂ ⋯ w_k)` of a product of scalar
weights, the training objective of a depth-`k` linear network of width one. Under a standard random
initialization and mild assumptions on `f`, the number of iterations gradient descent needs to
converge grows exponentially with the depth `k`; `exp(Õ(k))` iterations also suffice. Experiments
in the paper suggest the same when each weight is a matrix.
