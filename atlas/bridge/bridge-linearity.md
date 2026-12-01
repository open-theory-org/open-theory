+++
id = "bridge-linearity"
kind = "local-to-global"
axis = "task"
access = "queries"
primitives = ["add-hom"]
check = "OpenTheory.Bridge.linearityCheck"
query = "(x, y) uniform on V × V"
population = "uniform on V"
constant = "1"
hypotheses = ["V a finite abelian group with x + x = 0 (an F2-vector space)", "labels in ZMod 2"]
status = "proved"
lean = ["OpenTheory.Bridge.Linearity.blr", "OpenTheory.Bridge.linearity_localToGlobal", "OpenTheory.Bridge.locate_linearity"]
blueprint = "thm:bridge-linearity"
references = []
+++
# Local-to-global: linearity over F2 (BLR), constant 1

Check `f x + f y = f (x + y)` on uniform pairs. By BLR the distance to the additive maps is at most
the rejection rate.
