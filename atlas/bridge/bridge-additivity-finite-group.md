+++
id = "bridge-additivity-finite-group"
kind = "local-to-global"
axis = "task"
access = "queries"
primitives = ["add-hom"]
check = "OpenTheory.Bridge.linearityCheck"
query = "(x, y) uniform on G × G"
population = "uniform on G"
constant = "(3 − √5)/2, valid when the rejection rate is below 1/6"
hypotheses = ["G a finite abelian group with measurable singletons", "labels in any abelian group (in particular ZMod p)", "thresholded: the bound holds only below rejection rate 1/6, so the tester needs τ + t ≤ 1/6"]
status = "proved"
lean = ["OpenTheory.Bridge.LinearityZMod.blr", "OpenTheory.Bridge.LinearityZMod.rej_eq_zero_of_isAddHom", "OpenTheory.Bridge.rej_linearityCheck_eq_zmod", "OpenTheory.Bridge.localToGlobal_zmod_of_lt", "OpenTheory.Bridge.locate_of_lt", "OpenTheory.Bridge.locate_zmod"]
blueprint = "thm:bridge-zmod"
references = []
+++
# Local-to-global: additivity on a finite abelian group

The additivity check `f x + f y = f (x + y)` on uniform pairs of a finite abelian group: an additive
task never fails it, and a task failing it with rate `rej < 1/6` is within `((3 − √5)/2) rej` of an
additive map (majority vote). The row of docs/atlas.md §4 for modular addition.
