import Theory.Generative.Milestone1
import Bridge.Generative.Rules
import Assumptions.Generative.WellPosed
import Assumptions.Generative.Isolation

/-! # Top-Layer Generative Seed Registry (`Specs/Generative/SeedTheory.lean`)

Top-layer aggregator (`Specs` layer) unifying all Milestone 1 generative modules across the
layering DAG (`Foundations.Generative` → `Assumptions.Generative` → `Theory.Generative` →
`Bridge.Generative` → `Specs.Generative`) so `formal/OpenTheory.lean` and `tools/generative/CertifyGraph.lean`
have a single complete entry point.
-/

namespace OpenTheory.Specs.Generative

open OpenTheory.Generative

/-- Canonical list of all Milestone 1 structural extension DAG contexts rooted at `ctxBare`. -/
def m1Contexts : List (Ctx sig₀) :=
  [ ctxBare, ctxTop, ctxMetric, ctxMeas, ctxProb, ctxCost, ctxBorelProb, ctxFull ]

/-- Canonical list of Milestone 1 distinguished propositions on `ctxFull`. -/
def m1CorePropositions : List (String × RawNode sig₀.nSorts) :=
  [ ("formContF", formContF),
    ("formContG", formContG),
    ("formContGF", formContGF),
    ("formLipF", formLipF),
    ("formLipG", formLipG),
    ("formLipGF", formLipGF),
    ("formMeasF", formMeasF),
    ("formMeasGF", formMeasGF),
    ("formProbE1", formProbE1),
    ("formProbE2", formProbE2),
    ("formProbUnion", formProbUnion),
    ("formCostF", formCostF),
    ("formCostG", formCostG),
    ("formCostGF", formCostGF) ]

/-- Every Milestone 1 distinguished proposition is kernel-checked well-formed on `ctxFull`. -/
theorem m1CorePropositions_all_wf :
    ∀ p ∈ m1CorePropositions, FormWF sig₀ ctxFull.activeStructs ctxFull.freeTys p.2 := by
  intro p hp
  simp only [m1CorePropositions, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hwf_formContF
  · exact hwf_formContG
  · exact hwf_formContGF
  · exact hwf_formLipF
  · exact hwf_formLipG
  · exact hwf_formLipGF
  · exact hwf_formMeasF
  · exact hwf_formMeasGF
  · exact hwf_formProbE1
  · exact hwf_formProbE2
  · exact hwf_formProbUnion
  · exact hwf_formCostF
  · exact hwf_formCostG
  · exact hwf_formCostGF

end OpenTheory.Specs.Generative

