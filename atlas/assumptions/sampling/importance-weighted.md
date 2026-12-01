+++
id = "importance-weighted"
axis = "sampling"
family = "corrupted"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.ImportanceWeighted"]
reuses = ["Mathlib: Measure.AbsolutelyContinuous, Measure.rnDeriv"]
implies = [{ id = "shifted", lean = "OpenTheory.Assumptions.Sampling.ImportanceWeighted.shifted" }]
references = []
+++
# Sampling: Importance sampling

IID draws from a proposal law `Q` that dominates the example law (`ρ ≪ Q`), so the learner can reweight each example by the density `dρ/dQ`.
