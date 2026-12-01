+++
id = "digits-quantized-mlp"
theorem = "finite-class-deviation"
claim = "the saved network's population zero-one error is at most 27/56 (about 48%) with probability at least 95%"
artifact = "formal/certificates/CertifiedDigits/QuantizedMLPDigits.lean"
assumes = ["the 1400 training rows are an IID sample of the deployment law"]
status = "proved"
lean = ["OpenTheory.QuantizedMLP.digits_certificate", "OpenTheory.QuantizedMLPDigits.training_errors", "OpenTheory.QuantizedMLPDigits.empirical_error"]
blueprint = "lem:quantized_mlp_certificate"
references = []
+++
# Certificate: a quantized 16–4–10 MLP on the digits training split

A saved two-bit ReLU network (16 inputs, 4 hidden units, 10 classes) trained on 1400 rows of the
8×8 digits. The kernel counts 325 training errors (empirical error 13/56), and the finite-class
deviation bound over all two-bit codes of this architecture, which holds for any learner that
selects a code from the sample, gives population error at most 13/56 + 1/4 = 27/56 except with
probability 1/20.
