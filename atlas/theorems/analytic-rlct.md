+++
id = "analytic-rlct"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bayes-posterior"]
region_lean = "informal"
lean = ["OpenTheory.Singular.exists_isRLCT"]
blueprint = "thm:analytic_rlct"
references = [{ key = "aoyagi2005stochastic", relation = "background" }]
+++
# T4: Every analytic model has a rational learning coefficient

Singular learning theory: the learning coefficient governs Bayesian generalization. The Lean
statement is about the analytic function `K` and a prior density only. It shows that the coefficient
exists and is rational. The link from `K` to IID data and a Bayes posterior (Watanabe's free-energy
asymptotics) is the informal part of the region.
