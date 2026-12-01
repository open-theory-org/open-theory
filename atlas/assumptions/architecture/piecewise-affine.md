+++
id = "piecewise-affine"
axis = "architecture"
family = "regularity"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.PiecewiseAffine"]
reuses = ["Mathlib: AffineMap"]
anchors = ["def:grammar-analytic-properties"]
references = []
+++
# Architecture: Piecewise affine

Each `f_θ` is continuous and agrees at every input with one of finitely many affine maps, as ReLU networks do (proved for the grammar MLP, residual MLP and deep ReLU MLPs in `Grammar.Properties`). Continuity excludes pathological examples such as the indicator of the rationals.
