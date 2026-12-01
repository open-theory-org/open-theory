+++
id = "in-context-retrieval"
quantity = "T3"
modality = "upper"
status = "proved"
region = ["associative-retrieval", "single-head", "gradient-descent", "squared"]
region_lean = "informal"
lean = ["OpenTheory.InContextRetrieval.icl_retrieval_error_exponential_decay", "OpenTheory.InContextRetrieval.icl_step_complexity_certificate", "OpenTheory.InContextRetrieval.icl_population_risk_bound"]
blueprint = "lem:in_context_retrieval"
references = []
+++
# T3 upper bound: an attention head learns associative retrieval

For a hard-masked attention head with an initial logit margin `γ₀` at the target key, score steps
with key separation `Δ` grow the margin linearly (`γ₀ + T η Δ` after `T` steps), so the attention
weight off the target, and the retrieval error, decay exponentially; the lemma gives the number of
steps to reach a target error and a population risk bound.
