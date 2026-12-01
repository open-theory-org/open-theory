+++
id = "occam-binomial"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "zero-one", "countable-class"]
region_lean = "statement"
lean = ["OpenTheory.Regions.occam_binomial", "OpenTheory.BinomialTail.occam_binomial"]
blueprint = "thm:occam_binomial"
references = [{ key = "blumer1987occam", relation = "formalizes" }]
+++
# T4: Binomial Occam bound

Countable class with prior weights, 0/1 loss, IID sample. `Regions.occam_binomial` states it on a
setting with `Sampling.IID`, `Objective.ZeroOne` and `Architecture.CountableClass`.
