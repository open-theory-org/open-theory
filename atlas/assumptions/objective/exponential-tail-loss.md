+++
id = "exponential-tail-loss"
axis = "objective"
family = "form"
status = "planned"
lean = []
reuses = []
references = []
+++
# Objective: Exponentially tailed loss

A margin loss `ℓ(y f(x))` with an exponential tail, such as the exponential loss `e^(−z)` or the
logistic loss `log(1 + e^(−z))`: on separable data its infimum is not attained, and gradient methods
drift towards a maximum-margin direction.
