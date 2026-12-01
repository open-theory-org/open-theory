+++
id = "digits-pacbayes-mlp"
theorem = "catoni-pac-bayes"
claim = "the saved network's population zero-one error is at most 799/10000 (7.99%) with probability at least 95%"
artifact = "formal/certificates/CertifiedDigits/PACBayesMLPDigits.lean"
assumes = ["the 397 held-out rows are an IID sample of the deployment law", "the held-out rows are independent of the training of the network and of the prior's centre"]
status = "proved"
lean = ["OpenTheory.PACBayesMLPDigits.heldout_certificate", "OpenTheory.PACBayesMLPDigits.heldout_errors", "OpenTheory.PACBayesMLPDigits.heldout_pacBayes", "OpenTheory.QuantizedMLP.dirac_certificate"]
blueprint = "lem:pacbayes_mlp_certificate"
references = []
+++
# Certificate: PAC-Bayes for a 64–16–10 MLP on held-out digits

Catoni's bound with a product prior centred on a reference network and a Dirac posterior on the
saved two-bit network: the kernel counts 16 errors on 397 held-out rows, and the bound gives
population error at most 7.99% except with probability 1/20.
