+++
id = "truncated-svd-risk"
quantity = "T4"
modality = "exact"
status = "proved"
region = ["fixed-design", "linear-map", "additive-noise", "gaussian-noise", "svd-truncation", "squared"]
region_lean = "informal"
lean = ["OpenTheory.TruncationRank.tendsto_risk_iid", "OpenTheory.TruncationRisk.tendsto_risk", "OpenTheory.TruncationRank.rankL_eq_rankR"]
blueprint = "thm:truncation_risk"
references = []
+++
# T4 exact: the risk of the truncated SVD is the manifold dimension

For a rank-`r` target `W` whose nonzero squared singular values are at least `s₂`, observed as
`W + n^(-1/2) Z` with i.i.d. Gaussian entries, the singular-value truncation at `τ < s₂` has
`n E‖Ŵₙ − W‖²_F → r (M + N − r)`, the dimension of the manifold of rank-`r` matrices.
