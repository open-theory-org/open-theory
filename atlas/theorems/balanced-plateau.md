+++
id = "balanced-plateau"
quantity = "T3"
modality = "exact"
status = "proved"
region = ["fixed-design", "linear-map", "additive-noise", "gaussian-noise", "deep-linear", "gradient-flow", "small-init", "balanced-init", "squared"]
region_lean = "informal"
lean = ["OpenTheory.Plateau.balanced_plateau_eq_trunc", "OpenTheory.Plateau.balanced_plateau_diag"]
blueprint = "thm:balanced_plateau"
references = []
+++
# T3 exact: the plateau from a balanced start

Gradient flow of the two-layer linear network from a balanced start `ε (A₀, B₀)`
(`A₀ A₀ᵀ = B₀ᵀ B₀`) whose signal directions are linearly independent reaches, on the good event and
at time `√(2/s₂) log(1/ε)` as `ε → 0`, the truncated SVD. No alignment of the start with the data
is assumed.
