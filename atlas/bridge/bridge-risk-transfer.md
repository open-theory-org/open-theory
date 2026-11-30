+++
id = "bridge-risk-transfer"
kind = "transfer"
axis = "task"
constant = "B ε for a risk bound; 2 B ε for a comparison of two parameters"
hypotheses = ["per setting: the retaskings of the setting to the targets of T (same population, model and loss) satisfy the bound", "finite ε (Near ∞ T contains every noiseless setting)", "loss with values in [0, B]", "finite population", "measurable loss of the parameters", "measurable targets in T", "population risk of fixed parameters only: the sampling law changes with the task"]
status = "proved"
lean = ["OpenTheory.Bridge.risk_eq_integral", "OpenTheory.Bridge.abs_risk_sub_le", "OpenTheory.Bridge.RetaskBound", "OpenTheory.Bridge.risk_le_of_near", "OpenTheory.Bridge.risk_le_compare_of_near", "OpenTheory.Bridge.Holds.near", "OpenTheory.Bridge.Holds.near_compare", "OpenTheory.Bridge.exampleSetting_mem"]
blueprint = "thm:bridge-holds-near"
references = []
+++
# Transfer: a risk bound on the retaskings to T holds on Near ε T at price B ε

Two settings that differ only in their noiseless target have risks within `B · taskDist`. The
transfer is per setting: if every retasking of `s` to a target of `T` gives risk at most `b`, and
`s ∈ Near ε T`, then `s` has risk at most `b + B ε`. `exampleSetting_mem` exhibits a setting outside
`TaskIn T` that meets all the premises.
