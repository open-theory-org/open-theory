+++
id = "normal-crossing-rlct"
quantity = "T4"
modality = "exact"
status = "proved"
region = ["iid", "realizes", "bayes-posterior", "log-loss", "normal-crossing-loss"]
region_lean = "informal"
lean = ["OpenTheory.Singular.isRLCT_monomial", "OpenTheory.Singular.zetaIntegral_monomial", "OpenTheory.Singular.zeta_monomial", "OpenTheory.Singular.isRLCT_toy"]
blueprint = "thm:normal_crossing_rlct"
references = []
+++
# T4 exact: the learning coefficient of a normal-crossing model

On `(0, 1)^d` with `K(y) = ∏ yᵢ^(2kᵢ)` and prior density `∏ yᵢ^hᵢ`, the real log canonical
threshold is `λ = minᵢ (hᵢ + 1)/(2kᵢ)`, read off the first pole of the zeta function. It is the
coefficient of the Bayes free energy and generalization error (`λ log n`, `λ/n`), and resolution
of singularities brings every analytic model to this form locally. The toy models `y = a bᵏ x`
are instances.
