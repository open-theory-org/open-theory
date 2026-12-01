+++
id = "bayes-scale-invariant-prior"
quantity = "T4"
modality = "exact"
status = "proved"
region = ["additive-noise", "gaussian-noise", "scale-invariant-prior", "squared"]
region_lean = "informal"
lean = ["OpenTheory.BayesToy.bayes_second_moment", "OpenTheory.BayesToy.postMean_eq", "OpenTheory.BayesToy.moment_identity"]
blueprint = "thm:bayes_scale_invariant"
references = []
+++
# T4 exact: the Bayes second moment under a scale-invariant prior

Observe `z ~ N(u, 1)` with the improper prior `|u|^(α-1) du`. Under the truth `u = 0`, the posterior
mean `m(z)` has `E[m(z)²] = α`. For the singular toy models `y = a bᵏ x` (`α = 1/k`) this is the
Bayes generalization coefficient `α/2 = 1/(2k)`, the learning coefficient.
