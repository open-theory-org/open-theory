+++
id = "bridge-limit-ae-version"
kind = "limit"
axis = "task"
access = "samples"
primitives = ["continuous", "lipschitz"]
against = []
downward = true
hypotheses = ["deterministic measurable task ℝ → ℝ", "population with no atoms (NullSingletonClass)", "IID samples"]
status = "proved"
lean = ["OpenTheory.Bridge.Limits.untestable_of_ae_eq", "OpenTheory.Bridge.Limits.exists_ae_eq_not_continuous", "OpenTheory.Bridge.Limits.exists_ae_eq_not_lipschitz"]
anchors = ["thm:w8-design-marginals"]
references = []
+++
# Limit: continuity and Lipschitzness from samples

Two deterministic targets equal almost everywhere under the population induce the same IID dataset
law at every sample size (`untestable_of_ae_eq`). When the population on ℝ gives singletons zero
mass (`NullSingletonClass`), every measurable target ℝ → ℝ agrees almost everywhere with a
discontinuous (hence non-Lipschitz) measurable version. No sample-based test can separate
continuous or Lipschitz targets, or any stronger task regularity implying them, from their
complements.
