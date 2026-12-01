+++
id = "stream-prefix"
axis = "sampling"
family = "stream"
status = "informal"
lean = ["OpenTheory.Assumptions.Stream.firstK"]
reuses = ["Mathlib: Kernel.traj (Ionescu-Tulcea)"]
anchors = ["lem:logic_stream_iid"]
references = []
+++
# Sampling: The first n examples of a stream

The dataset is the `n`-prefix `firstK n S` of a stream sampling law `S` on `(X × Y)^ℕ`
(`StreamSampling`, built by Ionescu-Tulcea from step kernels): online and streaming data seen at a
fixed sample size. IID sampling is the prefix of the IID stream (`prefix_iid_eq`). Quantities over
the whole stream (regret, `n → ∞`) are outside the fixed-size setting.
