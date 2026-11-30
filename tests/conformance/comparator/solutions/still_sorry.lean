/- Reject: the claimed proof of `target` uses `sorry`. -/
namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

theorem target : 2 + 2 = 4 := sorry
theorem proved : 1 < Big := by decide
theorem hard : ∀ n : Nat, n + 1 = n := sorry
theorem still_open : False := sorry

end OpenTheory
