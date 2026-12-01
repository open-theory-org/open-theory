+++
id = "bridge-junta"
kind = "local-to-global"
axis = "task"
access = "queries"
primitives = ["junta"]
check = "OpenTheory.Bridge.flipCheck"
query = "(x, i): x uniform on ι → ZMod 2, i uniform among the coordinates outside J; flip coordinate i"
population = "uniform on ι → ZMod 2"
constant = "half the number of coordinates outside J"
hypotheses = ["Boolean inputs ι → ZMod 2, ι finite", "any label type"]
status = "proved"
lean = ["OpenTheory.Bridge.Junta.exists_junta_dist_le", "OpenTheory.Bridge.rej_flipCheck", "OpenTheory.Bridge.junta_localToGlobal", "OpenTheory.Bridge.locate_junta", "OpenTheory.Bridge.juntaCheck", "OpenTheory.Bridge.juntaCheck_of_junta"]
anchors = ["lem:junta-complete", "cor:junta-check"]
references = []
+++
# Local-to-global: juntas on the Boolean cube

Flip one uniform coordinate outside `J` of a uniform input and check that `f` does not change. The hybrid
argument (`Junta.exists_junta_dist_le`) re-randomizes the coordinates outside `J` one at a time,
which puts `f` within half the number of coordinates outside `J` times the rejection rate of a
junta on `J`. The resampling check
`juntaCheck` over a general alphabet has completeness in Lean but no proved constant.
