+++
id = "binomial-test-set"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid"]
region_lean = "statement"
lean = ["OpenTheory.Regions.sampling_count_le", "OpenTheory.BinomialTail.sampleLaw_count_le"]
blueprint = "thm:binomial_test_set"
references = [{ key = "clopper1934use", relation = "formalizes" }]
+++
# T4: Exact binomial law of a held-out error count

For any measurable event, the count among `n` IID draws is binomial. `Regions.sampling_count_le` states it on a
setting with `Sampling.IID`, from `BinomialTail.sampleLaw_count_le`.
