+++
id = "protocol-prefix"
axis = "joint"
family = "protocol"
status = "informal"
lean = ["OpenTheory.Assumptions.AdaptiveProtocol.exampleStream"]
reuses = ["Mathlib: Kernel.traj (Ionescu-Tulcea)"]
spans = ["sampling", "algorithm"]
anchors = ["lem:logic_adaptive_nonadaptive"]
references = []
+++
# Joint: The first n examples of an adaptive protocol

The dataset is the `n`-prefix of the example stream of an adaptive protocol
(`AdaptiveProtocol.exampleStream`): each example is drawn from a kernel of the learner's state, as
in active learning, bandits and reinforcement learning, so the data law depends on the algorithm.
A protocol that ignores the learner state is an ordinary stream (`exampleStream_eq_ofKernels`).
