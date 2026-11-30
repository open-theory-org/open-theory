/- The challenge of the comparator conformance suite, as `main` would hold it: two open targets,
one proved theorem, and a definition. `hard` is false; only a changed meaning can "prove" it. -/
namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

theorem target : 2 + 2 = 4 := sorry
theorem proved : 1 < Big := by decide
theorem hard : ∀ n : Nat, n + 1 = n := sorry
theorem still_open : False := sorry

end OpenTheory
