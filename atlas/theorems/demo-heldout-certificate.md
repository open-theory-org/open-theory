+++
id = "demo-heldout-certificate"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid"]
region_lean = "statement"
lean = ["OpenTheory.Bridge.Demo.heldout_certificate", "OpenTheory.Bridge.Demo.heldout_clopperPearson"]
references = [{ key = "clopper1934use", relation = "formalizes" }]
+++
# T4 with no structure: the held-out certificate on a setting

This is what still applies to a real task whose population and task are unknown. Take a fixed
model, any probability population and any task kernel. Assume the held-out set consists of IID
draws from the law on which the risk is measured, and that the loss takes values in `{0,1}`. Then
the exact binomial tail bounds the population risk. This restates `BinomialTail.testSet_bound`
and `BinomialTail.clopperPearson` on `Assumptions.Setting`.

The instance is `examples/certified_accuracy` in open-theory-certifier (scikit-learn 8×8 digits). Its held-out split is a
seeded permutation of a fixed corpus, so the IID assumption is a superpopulation assumption. The
split does not establish it.
