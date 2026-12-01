+++
id = "markov-chain"
axis = "sampling"
family = "dependent"
status = "defined"
lean = ["OpenTheory.Assumptions.Sampling.MarkovChain", "OpenTheory.Assumptions.Sampling.firstValues"]
reuses = ["Mathlib: Kernel.trajMeasure (Ionescu-Tulcea), Kernel.comap"]
references = []
+++
# Sampling: Markov chain

The examples are the first `n` states of a Markov chain on `X × Y`, from an initial law and a transition kernel `K`: example `k + 1` is drawn from `K` at example `k` (the process is built by Mathlib's Ionescu-Tulcea theorem, `Kernel.trajMeasure`).
