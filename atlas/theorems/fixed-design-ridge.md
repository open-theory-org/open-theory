+++
id = "fixed-design-ridge"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["fixed-design", "additive-noise", "squared", "linear"]
region_lean = "informal"
lean = ["OpenTheory.RidgeRisk.fixed_design_mse", "OpenTheory.KernelRidge.fixed_design_kernel_mse", "OpenTheory.KernelRidge.prediction_eq_kernelRidge"]
blueprint = "lem:ridge_risk"
references = []
+++
# T4: Fixed-design ridge risk

Bias plus noise times degrees of freedom.
