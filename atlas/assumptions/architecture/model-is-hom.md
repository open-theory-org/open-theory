+++
id = "model-is-hom"
axis = "architecture"
family = "symmetry"
status = "defined"
lean = ["OpenTheory.Assumptions.Architecture.ModelIsHom"]
reuses = ["Mathlib: FunLike"]
implies = [{ id = "positively-homogeneous", lean = "OpenTheory.Assumptions.Architecture.ModelIsHom.positivelyHomogeneous" }]
references = []
+++
# Architecture: Every network is a morphism

The task generator `IsHom F` applied to each `f_θ`: linear, additive, monotone, continuous or equivariant networks, for any Mathlib map type `F`.
