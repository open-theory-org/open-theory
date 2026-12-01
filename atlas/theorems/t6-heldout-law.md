+++
id = "t6-heldout-law"
quantity = "T4"
modality = "universal"
status = "proved"
region = ["iid", "probability", "zero-one"]
region_lean = "statement"
lean = ["OpenTheory.Regions.universal_heldout_errors", "OpenTheory.Regions.sampling_numErrors_le"]
blueprint = "thm:regions_t6_heldout"
references = [{ key = "clopper1934use", relation = "background" }]
+++
# T4 universality: the held-out error law depends only on the risk

On IID data with the `0-1` loss, the number of errors of a fixed parameter is `Binomial(n, r)`,
where `r` is its risk, whatever the population, task, architecture or algorithm. So the error count
has the same law across the region where `r` is fixed (`Universal` with `ε = 0`). This is why the
held-out certificate needs no structural assumption on the task.
