+++
id = "param-ball-cover"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bounded01", "lipschitz-in-output", "lipschitz-in-params", "norm-bounded"]
region_lean = "informal"
lean = ["OpenTheory.TrajectoryGeneralization.approx_erm_trajectory_excess_risk_tail", "OpenTheory.TrajectoryGeneralization.contractive_trajectory_generalization_tail", "OpenTheory.TransformerGeneralization.transformer_approx_erm_excess_risk_tail", "OpenTheory.ConvolutionalGeneralization.conv_approx_erm_excess_risk_tail"]
blueprint = "lem:trajectory_generalization"
references = []
+++
# T4 upper bound: approximate ERM over a parameter ball

When the loss of a prediction is Lipschitz and bounded in `[0, 1]` and the model is Lipschitz in its
parameters, the parameter-to-loss map is Lipschitz, so a grid of the parameter ball of radius `R`
covers the loss class. Approximate empirical risk minimization over the ball then has excess risk
of order `√(p log(R L / δ) / n)` with high probability. The radius can be the one a training
trajectory provably stays in (contractive or coercive dynamics). Instances: two-layer networks,
Transformers and a convolutional network.
