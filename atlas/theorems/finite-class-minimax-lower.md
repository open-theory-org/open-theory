+++
id = "finite-class-minimax-lower"
quantity = "T4"
modality = "lower"
status = "published"
region = ["iid", "zero-one", "finite-class"]
region_lean = "informal"
lean = []
references = [{ key = "shalevshwartz2014understanding", relation = "proves" }]
+++
# T4 lower bound: the sample complexity of finite classes

The quantitative fundamental theorem of statistical learning (Shalev-Shwartz and Ben-David 2014,
Theorem 6.8) bounds the sample complexity of a class of VC dimension `d` from below: in the agnostic
case every learner needs at least `C (d + log(1/δ)) / ε²` IID examples to reach excess zero-one risk
`ε` with probability `1 − δ` for every law, and `C (d + log(1/δ)) / ε` in the realizable case. The
class of all labelings of `⌊log₂ N⌋` points is a finite class of `N` classifiers with
`d = ⌊log₂ N⌋`, so finite classes need `Ω(log N / ε²)` examples: the `√(log N / n)` deviation of
the finite-class upper bounds cannot be improved in general.
