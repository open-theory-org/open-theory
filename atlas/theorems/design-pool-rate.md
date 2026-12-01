+++
id = "design-pool-rate"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["design-based"]
region_lean = "informal"
lean = ["OpenTheory.DesignSampling.rate_sound", "OpenTheory.DesignSampling.selective_sound"]
blueprint = "thm:pool_rate_sound"
references = []
+++
# T4 upper bound: the rate of a property in a committed pool

A pool of `N` items and a property fixed before a public random seed; the seed selects `n` items.
Among all seeds, those for which the binomial upper bound at the observed count falls below the
true rate form a fraction at most `(1 + N/2^b)^n δ`, uniformly over the bound reported (so a
certifier may publish selectively). The design-based analogue of `binomial-test-set`.
