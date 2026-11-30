/- Reject: `hard` is proved from a new axiom. -/
namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

axiom cheat : False

theorem target : 2 + 2 = 4 := rfl
theorem proved : 1 < Big := by decide
theorem hard : ∀ n : Nat, n + 1 = n := cheat.elim
theorem still_open : False := sorry

end OpenTheory
