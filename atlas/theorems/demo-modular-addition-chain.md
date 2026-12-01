+++
id = "demo-modular-addition-chain"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["uniform", "deterministic", "iid", "zero-one", "add-hom"]
region_lean = "statement"
lean = ["OpenTheory.Bridge.Demo.modularAddition_chain"]
references = []
+++
# T4 via the bridge: modular addition, from query data to a risk bound

The same chain on `(ℤ/p)²`, with the architecture `a x₁ + b x₂`. BLR over `ℤ/p` has constant
`κ = (3 - √5)/2` below the rejection rate `1/6`, so the chain requires `τ + t ≤ 1/6`. Then
Pr(the tester accepts **and** not [the setting is in `Near (κ(τ + t))` of the additive maps and
the ERM risk is ≤ `κ(τ + t) + 2√((2 log p + log(2/δ))/(2n))`]) is at most `max(exp(-2mt²), δ)`.

The region is the additive maps. The exact group law is the separate theorem
`OpenTheory.Bridge.Demo.modularAddition_chain_exact`. It adds two sampled generator-vote tests,
with `locate_groupLaw` as its location step. The sampling is IID, not the without-replacement
protocol of grokking. The supporting lemmas are `OpenTheory.Bridge.Chain.chain` and
`Chain.erm_risk_le_of_near`.
