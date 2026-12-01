+++
id = "t1-iid-identifies"
quantity = "T1"
modality = "upper"
status = "proved"
region = ["iid", "probability"]
region_lean = "statement"
lean = ["OpenTheory.Regions.identifiable_law", "OpenTheory.Regions.identifiable_population", "OpenTheory.Regions.task_ae_eq_of_sampling_eq", "OpenTheory.Regions.law_eq_of_sampling_eq"]
blueprint = "thm:regions_t1_iid"
references = []
+++
# T1: IID data identify the law, the population and the task

With `n ≥ 1` IID examples, a probability population and a Markov task, the dataset law determines
the law of one example (its first coordinate) and the population (its input marginal). It also
determines the task almost everywhere on the population when the inputs are countable or the labels
countably generated (Mathlib's `Kernel.ae_eq_of_compProd_eq`). Off the support of the population
nothing is identified; `t5-no-extrapolation` turns this into a lower bound.
