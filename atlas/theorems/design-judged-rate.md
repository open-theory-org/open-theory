+++
id = "design-judged-rate"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["design-based"]
region_lean = "informal"
lean = ["OpenTheory.JudgedRate.bad_frac", "OpenTheory.JudgedRate.Claim.sound", "OpenTheory.JudgedRate.Claim.sound_alarms"]
blueprint = "thm:judged_rate"
references = [{ key = "angelopoulos2023prediction", relation = "adapts" }]
+++
# T4 upper bound: a failure rate from a judge and a few gold labels

A judge's verdicts are committed for every pool item; a seed samples `n` items with gold labels on
the first `m`. Certificates on the judge's failures and on its misses bound the true failure rate,
except on a fraction of seeds bounded by the sum of the parts: an exact, finite-sample form of
prediction-powered inference.
