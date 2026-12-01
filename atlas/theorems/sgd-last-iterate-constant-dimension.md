+++
id = "sgd-last-iterate-constant-dimension"
quantity = "T3"
modality = "upper"
status = "open"
region = ["sgd", "convex-in-params", "lipschitz-in-params", "param-dim-le"]
region_lean = "informal"
lean = []
references = [{ key = "koren2020open", relation = "poses" }, { key = "liu2021finaliterate", relation = "background" }]
+++
# T3 upper bound (open): the last iterate of SGD in constant dimension

Stochastic gradient descent on a convex, Lipschitz objective: the expected suboptimality of the
*last* iterate after `T` steps is known to be `O(log T / √T)` in any dimension, and the `log T`
factor is necessary when the dimension grows with `T`. Koren and Segal (COLT 2020) point out that
the gap between this and the `Ω(1/√T)` lower bound is open when the dimension `d` is a constant
independent of `T`, even for `d = 1`, give evidence that the rate is `Θ(1/√T)` in one dimension,
and conjecture the same in every constant dimension. Liu and Lu (2021) prove `Ω(log d / √T)` lower
bounds for `d ≤ T`, consistent with the conjecture, and add evidence for `d = 1`.

**Open:** the last iterate of SGD reaches expected suboptimality `O(1/√T)` on convex Lipschitz
objectives over `ℝ^d` with `d` constant.
