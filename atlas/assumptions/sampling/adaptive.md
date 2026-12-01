+++
id = "adaptive"
axis = "sampling"
family = "dependent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.Adaptive", "OpenTheory.Assumptions.Sampling.firstValues"]
reuses = ["Mathlib: Kernel.trajMeasure (Ionescu-Tulcea), Kernel.compProd, Measure.compProd"]
references = []
+++
# Sampling: Adaptive or active

The next input depends on the previous examples: the first input is drawn from an initial law, input `k + 1` from a policy kernel `π k` given the examples so far, and every input is labelled by the task `κ` (active learning, sequential design).
