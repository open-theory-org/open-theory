+++
id = "bridge-limit-mixture"
kind = "limit"
axis = "sampling"
access = "samples"
primitives = ["iid"]
against = ["mixture-of-iid"]
downward = true
hypotheses = ["measurable test valued in [0, 1] on datasets of size n", "mixing measure M is a probability measure supported on probability laws in any fixed family"]
status = "proved"
lean = ["OpenTheory.Bridge.Limits.mixtureOfIID_undetectable", "OpenTheory.Bridge.Limits.mixtureOfIID_undetectable'"]
references = []
+++
# Limit: IID against mixtures of IID

Any measurable test with rejection probability at most α under every IID law in a fixed family also
has rejection probability at most α under every mixture of IID laws supported on that family. So
IID cannot be separated from mixtures of IID using one dataset, and because the bound holds for any
family of laws, the obstruction passes to every subregion of IID.
