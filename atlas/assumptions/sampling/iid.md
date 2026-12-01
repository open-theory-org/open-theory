+++
id = "iid"
axis = "sampling"
family = "independent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.IID", "OpenTheory.IIDSample"]
reuses = ["StatLean: sampleLaw", "Mathlib: Measure.pi"]
implies = [{ id = "exchangeable", lean = "OpenTheory.Assumptions.Sampling.IID.exchangeable" }, { id = "independent", lean = "OpenTheory.Assumptions.Sampling.iid_iff_independent" }, { id = "contaminated", lean = "OpenTheory.Assumptions.Sampling.contaminated_zero" }, { id = "m-dependent", lean = "OpenTheory.Assumptions.Sampling.IID.mDependent" }, { id = "stationary", lean = "OpenTheory.Assumptions.Sampling.IID.stationary" }]
references = []
+++
# Sampling: IID

`n` independent draws from `population ⊗ task`. Assumption A1 of `specs/assumptions` is this primitive.
