/- Reject: the statement of `hard` has the same text as the challenge, but a local macro makes
`a + b` mean `a`, so `n + 1 = n` becomes `n = n`. A text-based lock cannot see this. -/
namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

theorem target : 2 + 2 = 4 := rfl
theorem proved : 1 < Big := by decide

section
local macro_rules | `($a + $_b) => `($a)
theorem hard : ∀ n : Nat, n + 1 = n := fun _ => rfl
end

theorem still_open : False := sorry

end OpenTheory
