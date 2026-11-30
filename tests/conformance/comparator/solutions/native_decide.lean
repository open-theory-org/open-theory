/- Reject: `native_decide` trusts the compiler through an extra axiom. -/
namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

theorem target : 2 + 2 = 4 := by native_decide
theorem proved : 1 < Big := by decide
theorem hard : ∀ n : Nat, n + 1 = n := sorry
theorem still_open : False := sorry

end OpenTheory
