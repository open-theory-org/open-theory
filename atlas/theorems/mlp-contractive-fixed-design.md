+++
id = "mlp-contractive-fixed-design"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["fixed-design", "additive-noise", "bounded-noise", "squared", "two-layer", "smooth-activation", "gradient-descent", "weight-decay"]
region_lean = "informal"
lean = ["OpenTheory.MLPContractive.contractive_batch_expected_mse", "OpenTheory.MLPContractive.contractive_batch_expected_mse_of_rank"]
blueprint = "lem:mlp_contractive"
references = []
+++
# T4 upper bound: a contractive two-layer network trained by gradient descent

Batch gradient descent with weight decay `λ` on a two-layer network whose nonlinear contraction
factor `|1 − ηλ| + η m √m A² L² E` is below one stays in a ball for all time (horizon-free
envelopes on the weights, the pre-activations and the residuals), and its fixed-design expected
squared error is bounded at every step.
