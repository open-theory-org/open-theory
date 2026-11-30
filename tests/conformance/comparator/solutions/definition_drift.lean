/- Reject: `proved` is unchanged as text, but a definition it uses changed. -/
namespace OpenTheory

def Big : Nat := 1000
def SpecP : Prop := 1 < Big

theorem target : 2 + 2 = 4 := rfl
theorem proved : 1 < Big := by decide
theorem hard : ∀ n : Nat, n + 1 = n := sorry
theorem still_open : False := sorry

end OpenTheory
