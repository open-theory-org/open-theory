+++
id = "depth-separation-beyond-three"
quantity = "T2"
modality = "lower"
status = "open"
region = ["lipschitz", "continuous-uniform", "deep-mlp", "gen-torch-activation-activation-relu", "depth-le", "width-le"]
region_lean = "informal"
lean = []
references = [{ key = "telgarsky2021dlt", relation = "poses" }, { key = "vardi2020smallweights", relation = "background" }]
+++
# T2 lower bound (open): depth separation beyond depth three

Depth separations are known between two hidden layers and one (Eldan and Shamir) and between depth
`O(L²)` and depth `L` (Telgarsky 2015, 2016; the notes' Theorem 5.1). Telgarsky's notes record that
"other variants of this problem are open", with evidence that separating constant depths is hard:
Vardi and Shamir (2020) show that a separation between ReLU networks of constant depth `k ≥ 4` and
a larger constant depth would separate threshold circuits of depth `k − 2` from a larger constant
depth, a long-standing open problem in circuit complexity with a natural-proofs barrier.

**Open:** for some constants `k′ > k ≥ 3`, a family of functions on `[0, 1]^d`, with values and
Lipschitz constants polynomial in `d`, that ReLU networks of depth `k′` and size `poly(d)`
approximate within `ε` in `L²` of the uniform law, while every ReLU network of depth `k` and size
`poly(d)` has error at least `ε`.
