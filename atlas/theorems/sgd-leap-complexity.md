+++
id = "sgd-leap-complexity"
quantity = "T4"
modality = "upper"
status = "open"
region = ["iid", "std-gaussian", "multi-index", "two-layer", "sgd", "squared"]
region_lean = "informal"
lean = []
references = [{ key = "abbe2023leap", relation = "poses" }]
+++
# T4 upper bound (open): the leap-complexity conjecture for SGD

Abbe, Boix-Adserà and Misiakiewicz (COLT 2023) define the *leap* of a target with low-dimensional
support, a measure of how hierarchical it is, and conjecture that for `d`-dimensional uniform
Boolean or isotropic Gaussian inputs, SGD on fully connected networks learns such a target in time
`Θ̃(d^max(Leap(f), 2))`, the complexity of correlational statistical-query algorithms. They prove a
version of the conjecture for a class of functions on Gaussian inputs with two-layer networks,
under additional technical assumptions on how SGD is run, with a saddle-to-saddle dynamic that
learns the support coordinate by coordinate.

**Open:** the upper bound in general: online SGD on a two-layer network learns every target with
low-dimensional support on isotropic Gaussian (or uniform Boolean) inputs to small excess risk in
time `Õ(d^max(Leap(f), 2))`, without the extra assumptions on the run.
