+++
id = "bridge-lipschitz"
kind = "local-to-global"
axis = "task"
access = "samples"
primitives = ["lipschitz"]
check = "OpenTheory.Bridge.lipschitzCheck"
query = "(x, x'): a uniform pair of inputs"
population = "uniform on a finite pseudometric space X with N points"
constant = "N"
hypotheses = ["X finite", "population uniform on X", "real-valued targets"]
status = "proved"
lean = ["OpenTheory.Bridge.Lipschitz.exists_lipschitz_card_le", "OpenTheory.Bridge.Lipschitz.lipschitz_localToGlobal", "OpenTheory.Bridge.Lipschitz.locate_lipschitz", "OpenTheory.Bridge.lipschitzCheck_of_lipschitz"]
references = []
+++
# Local-to-global: Lipschitz real targets, constant N

Check `|f x - f x'| ≤ L · dist x x'` on pairs of independent draws from the uniform population
(passive samples). Off the inputs that belong to a violated pair, `f` is `L`-Lipschitz. Mathlib's
McShane extension (`LipschitzOnWith.extend_real`) extends it to the whole space, and each such
input is the first coordinate of its own violated pair. So the distance is at most `N` times the
rejection rate. The constant grows with the space. The dimension-free constants of the
property-testing literature, for particular domains and query laws, are open here.
