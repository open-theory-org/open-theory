+++
id = "bridge-tester"
kind = "tester"
axis = "task"
hypotheses = ["m IID queries from a probability law", "the target is fixed before the queries", "measurable violation set"]
status = "proved"
lean = ["OpenTheory.Bridge.count_upper_tail", "OpenTheory.Bridge.count_lower_tail", "OpenTheory.Bridge.accept_le", "OpenTheory.Bridge.reject_le", "OpenTheory.Bridge.reject_eq_zero", "OpenTheory.Bridge.locate_of_le", "OpenTheory.Bridge.locate", "OpenTheory.Bridge.locate_near"]
blueprint = "thm:bridge-locate"
references = []
+++
# Tester: accept iff at most τm of m local checks fail; the bridge theorem `locate`

Soundness and completeness at rate `exp (-2 m t²)` (Hoeffding on the binomial count). With
local-to-global constant `c`: P(accept ∧ distToSet > c (τ + t)) ≤ exp (-2 m t²).
