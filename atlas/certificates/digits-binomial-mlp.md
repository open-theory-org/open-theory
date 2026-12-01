+++
id = "digits-binomial-mlp"
theorem = "binomial-test-set"
claim = "the saved network's population zero-one error is at most 303/5000 (6.06%) with probability at least 95%"
artifact = "formal/certificates/CertifiedDigits/BinomialMLPDigits.lean"
assumes = ["the 397 held-out rows are an IID sample of the deployment law", "the held-out rows are independent of the training of the network"]
status = "proved"
lean = ["OpenTheory.BinomialMLPDigits.heldout_testSet_certificate", "OpenTheory.BinomialMLPDigits.tailNumerator_le", "OpenTheory.BinomialMLPDigits.heldout_clopperPearson"]
blueprint = "lem:binomial_mlp_certificate"
references = []
+++
# Certificate: a binomial test-set bound for the same 64–16–10 MLP

The test-set bound for the saved network of the PAC-Bayes certificate: 16 errors on 397 held-out
rows and `P(Bin(397, 303/5000) ≤ 16) ≤ 1/20`, checked by the kernel as an integer inequality, give
population error at most 6.06% except with probability 1/20 (the Clopper–Pearson bound).
