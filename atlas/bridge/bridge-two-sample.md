+++
id = "bridge-two-sample"
kind = "tester"
axis = "sampling"
access = "samples"
primitives = ["iid", "shifted"]
hypotheses = ["two independent samples of equal positive size, each IID from its own law", "a fixed finite class of measurable tests valued in [0,1]", "nonnegative threshold and tolerance"]
status = "proved"
lean = ["OpenTheory.Bridge.Sampling.statistic", "OpenTheory.Bridge.Sampling.Accepts", "OpenTheory.Bridge.Sampling.twoSampleLaw", "OpenTheory.Bridge.Sampling.soundness", "OpenTheory.Bridge.Sampling.completeness", "OpenTheory.Bridge.Sampling.risk_transfer"]
blueprint = "thm:w16-two-sample-soundness"
references = []
+++
# Two-sample tester for distribution shift

Accept when the maximum absolute difference in empirical test means is at most τ. With
tolerance s and m observations per law, the probability of acceptance with IPM above τ + 2s
is at most 4|𝒯| exp(-2ms²). When the IPM is at most τ - 2s, the same bound applies to
rejection. With probability at least one minus this bound, acceptance certifies a risk gap
of at most τ + 2s for all parameters whose losses belong to the battery.
