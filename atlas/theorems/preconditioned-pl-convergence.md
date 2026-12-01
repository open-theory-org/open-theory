+++
id = "preconditioned-pl-convergence"
quantity = "T3"
modality = "upper"
status = "proved"
region = ["preconditioned-pl-risk", "diagonal-preconditioned"]
region_lean = "informal"
lean = ["OpenTheory.PreconditionedDescent.preconditioned_pl_geometric_convergence", "OpenTheory.PreconditionedDescent.signGD_descent", "OpenTheory.PreconditionedDescent.diagonal_dominates_scalar_sgd"]
blueprint = "lem:preconditioned_descent"
references = []
+++
# T3 upper bound: diagonal preconditioning under coordinate-wise smoothness

Under a coordinate-wise sharpness bound with constants `Sᵢ`, the step sizes `ηᵢ = 1/Sᵢ` maximize the
progress of a step, sign descent decreases the objective, and under a preconditioned
Polyak–Łojasiewicz inequality the iterates converge geometrically. The lemma also proves that the
diagonal step beats the best scalar step by an exact gap, a comparison the atlas does not yet hold
as a modality.
