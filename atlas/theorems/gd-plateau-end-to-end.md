+++
id = "gd-plateau-end-to-end"
quantity = "T4"
modality = "exact"
status = "proved"
region = ["fixed-design", "linear-map", "additive-noise", "gaussian-noise", "deep-linear", "gradient-flow", "small-init", "aligned-init", "squared"]
region_lean = "informal"
lean = ["OpenTheory.Plateau.gd_plateau_end_to_end", "OpenTheory.Plateau.plateau_eq_trunc", "OpenTheory.Plateau.rotated_plateau", "OpenTheory.Plateau.good_event"]
blueprint = "thm:gd_plateau_end_to_end"
references = []
+++
# T4 exact: the gradient-descent plateau is the truncated SVD and pays the true dimension

A two-layer linear network `x ↦ B A x`, whitened design, data `W₀ + n^(-1/2) Z`. Off events of
vanishing probability, gradient flow from an aligned start of scale `ε` reaches, at time
`√(2/s₂) log(1/ε)` as `ε → 0`, the truncated SVD of the data, so its risk satisfies
`n E‖Ŵₙ − W₀‖²_F → r (M + N − r)`. The theorem also compares this with the Aoyagi–Watanabe
learning coefficient of the Bayes posterior, a comparison the atlas does not yet hold as a modality.
