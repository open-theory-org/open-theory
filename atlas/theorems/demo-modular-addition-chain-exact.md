+++
id = "demo-modular-addition-chain-exact"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["uniform", "deterministic", "iid", "zero-one", "group-law"]
region_lean = "informal"
lean = ["OpenTheory.Bridge.Demo.modularAddition_chain_exact"]
blueprint = "thm:w15-group-law-chain"
references = []
+++
# T4 upper bound: the modular-addition chain to the exact group law

The end-to-end chain for modular addition with the three-test locator of the exact law
`(a, b) ↦ a + b` (`bridge-group-law`): the probability that all three testers accept and either the
target lies outside the certified radius `η = κ(τ + t)` or the ERM predictor is farther than
`2η + 2√(log(2p²/δ)/(2n))` from addition is at most `max(exp(−2mt²), δ)`.
