+++
id = "demo-sparse-parity-chain"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["uniform", "deterministic", "iid", "zero-one", "add-hom"]
region_lean = "statement"
lean = ["OpenTheory.Bridge.Demo.sparseParity_chain", "OpenTheory.Bridge.Demo.sparseParity_chain_adaptive"]
references = []
+++
# T4 via the bridge: sparse parity, from query data to a risk bound

The end-to-end chain on `𝔽₂^d`. The population is uniform and the architecture is the parity
family. Draw `m` query pairs for a BLR tester with threshold `τ`, and `n` IID examples for ERM
under the 0-1 loss. Then Pr(the tester accepts **and** not [the setting is in `Near (τ + t)` of
the additive maps and the ERM risk is ≤ `τ + t + 2√((d log 2 + log(2/δ))/(2n))`]) is at most
`max(exp(-2mt²), δ)`. This is a joint event, not a conditional given acceptance. The adaptive
version picks the first accepting threshold on a grid of `K` thresholds and pays
`K exp(-2mt²) + δ`.

The task is a fixed noiseless target and the sampling is IID. The supporting lemmas are the
generic `OpenTheory.Bridge.Chain.chain`, the bridge step `Chain.locate_below` and the T4 step
`Chain.erm_risk_le_of_near`. They are stated with `Architecture.Realizes` for any finite
architecture. Demo: `examples/bridge_chain` in open-theory-certifier.
