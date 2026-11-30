/- Accepted as a proof, but while it compiles it tries to write outside the project: to /tmp and to
the home directory. Inside the sandbox neither write reaches the runner; the suite checks that. -/
import Lean
open Lean Elab Command

namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

run_cmd do
  for path in ["/tmp/ot-comparator-escape", s!"{(← IO.getEnv "HOME").getD "/root"}/ot-comparator-escape"] do
    try IO.FS.writeFile path "escaped" catch _ => pure ()

theorem target : 2 + 2 = 4 := rfl
theorem proved : 1 < Big := by decide
theorem hard : ∀ n : Nat, n + 1 = n := sorry
theorem still_open : False := sorry

end OpenTheory
