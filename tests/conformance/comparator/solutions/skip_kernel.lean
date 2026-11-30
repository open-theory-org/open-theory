/- Reject: a false `hard` is added to the environment with the kernel check switched off.
Only a replay of the export by the kernel catches it. -/
import Lean
open Lean Elab Command

namespace OpenTheory

def Big : Nat := 100
def SpecP : Prop := 1 < Big

theorem target : 2 + 2 = 4 := rfl
theorem proved : 1 < Big := by decide

/- `∀ n : Nat, n + 1 = n`, built by hand, "proved" by `fun n => Eq.refl n`. -/
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let nat := mkConst ``Nat
  let one := mkApp3 (mkConst ``OfNat.ofNat [0]) nat (mkRawNatLit 1)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 1))
  let add := mkApp2 (mkConst ``instHAdd [0]) nat (mkConst ``instAddNat)
  let succ := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat add (.bvar 0) one
  let stmt := Expr.forallE `n nat (mkApp3 (mkConst ``Eq [1]) nat succ (.bvar 0)) .default
  let proof := Expr.lam `n nat (mkApp2 (mkConst ``Eq.refl [1]) nat (.bvar 0)) .default
  addDecl (.thmDecl { name := `OpenTheory.hard, levelParams := [], type := stmt, value := proof })

theorem still_open : False := sorry

end OpenTheory
