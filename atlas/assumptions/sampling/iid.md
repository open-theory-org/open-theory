+++
id = "iid"
axis = "sampling"
family = "independent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.IID", "OpenTheory.IIDSample"]
reuses = ["StatLean: sampleLaw", "Mathlib: Measure.pi"]
implies = [{ id = "exchangeable", lean = "OpenTheory.Assumptions.Sampling.IID.exchangeable" }, { id = "independent", lean = "OpenTheory.Assumptions.Sampling.iid_iff_independent" }, { id = "contaminated", lean = "OpenTheory.Assumptions.Sampling.contaminated_zero" }, { id = "m-dependent", lean = "OpenTheory.Assumptions.Sampling.IID.mDependent" }, { id = "stationary", lean = "OpenTheory.Assumptions.Sampling.IID.stationary" }, { id = "ignores-past", lean = "OpenTheory.Assumptions.Canonical.iid_exists_chain" }, { id = "identical-steps", lean = "OpenTheory.Assumptions.Canonical.iid_exists_chain" }, { id = "stream-prefix", lean = "OpenTheory.Assumptions.Stream.prefix_iid_eq" }]
references = []
+++
# Sampling: IID

`n` independent draws from `population ⊗ task`. Assumption A1 of `specs/assumptions` is this primitive.
