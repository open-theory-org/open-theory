+++
id = "plateau-stopping-rule"
quantity = "T3"
modality = "exact"
status = "proved"
region = ["fixed-design", "linear-map", "additive-noise", "gaussian-noise", "deep-linear", "gradient-flow", "small-init", "aligned-init", "early-stopping", "squared"]
region_lean = "informal"
lean = ["OpenTheory.Plateau.stopping_rule_end_to_end", "OpenTheory.Plateau.stopping_rule", "OpenTheory.Plateau.hitTime", "OpenTheory.Plateau.trainLoss"]
blueprint = "thm:stopping_rule"
references = []
+++
# T3 exact: a training-loss threshold stops gradient flow on the plateau

Let `t̂` be the first time the training loss is at most `ρ ≤ s₂/4`. Off events of vanishing
probability, gradient flow from an aligned start of scale `ε`, stopped at `3t̂/2`, converges as
`ε → 0` to the truncated SVD, whose risk is `r (M + N − r)` (`gd-plateau-end-to-end`): a stopping
rule computable from the training loss alone lands on the plateau.
