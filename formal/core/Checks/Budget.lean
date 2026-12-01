import Checks.Registry

/-! # Evaluation budget of the certificate checks (untrusted, core Lean only)

A check's arguments include sizes: slot widths, halving depths, exponents. An absurd size makes
the evaluation build absurdly wide numbers. Lean's runtime then aborts the whole process when a
shift or power has an exponent that is not a machine word (`INTERNAL PANIC: Nat.shiftl exponent
is too big`), and smaller absurd sizes exhaust memory. A random corruption of an honest
certificate (two arguments swapped, so that a megabit input becomes a slot width) is enough.

So both lanes (`ot_check` and `ot_kernel`) first bound, from the arguments alone, the width of
the widest number the check and its `prepare` can build, and refuse a request over `limit` as a
usage error, before evaluating anything. Refusing never turns a rejection into an acceptance,
so nothing here is trusted and nothing here is proved: the bounds are generous over-estimates
read off the definitions in `Checks.MLP` and `Checks.PoolRate`. A new check registers its bound
in `widths`; a check without one is refused.
-/

namespace OpenTheory.Checks.Budget

/-- The widest number, in bits, that a request may make a check build: `2 ^ 32` bits (512 MiB). -/
def limit : Nat := 2 ^ 32

/-- Stands for "too wide": anything above `limit`. -/
def over : Nat := limit + 1

/-- Bit length (at least one). -/
def bits (x : Nat) : Nat := Nat.log2 x + 1

/-- `mlp-exact`, short certificate `s c wb D a₀ U Y`, then `n a E lg PW B` per layer. A layer
`[D] → [n]` builds at most: `2 ^ s`, `2 ^ wb`, `2 ^ ab` and `2 ^ lg`; the slot masks
`2 ^ (s·D)`, `2 ^ (s·n·E)` and `2 ^ (s·(n + 1))`; the gather mask, `2 ^ lg` copies `s·E` bits
apart of a `s·D`-bit mask, and its fold; the bound `D · 2 ^ wb · 2 ^ ab`, the product `PW · U`
and `c · σ · ones s n`. Their sum bounds each of them. -/
def mlpLayers (s c wb : Nat) : Nat → Nat → List Nat → Nat
  | D, ab, n :: a :: E :: lg :: PW :: _B :: rest =>
    if lg > 32 then over else
    let w := s * (D + n * E + E * 2 ^ lg + n + 1) + wb + ab + lg + bits c + bits D + bits PW
    if w > limit then over else max w (mlpLayers s c wb n a rest)
  | _, _, _ => 0

def mlpWidth : List Nat → Nat
  | s :: c :: wb :: D :: a₀ :: U :: _Y :: rest =>
    let w := mlpLayers s c wb D a₀ rest
    if w > limit then over else w + s + bits U
  | _ => 0

/-- The bit count `popTree l x` splits at `64 · 2 ^ l` bits. -/
def popWidth (l : Nat) : Nat := if l > 26 then over else 64 * 2 ^ l

/-- `pool x n l k a b d`: `b ^ n` and `d · bⁿ · P(Bin(n, a/b) ≤ k)`, whose Horner evaluation
(only when `k < n`) carries `C(n, i)`, `aⁱ` and a partial sum over `min k n` steps. -/
def poolWidth : List Nat → Nat
  | [_x, n, l, k, _a, b, d] =>
    max (popWidth l) (bits d + (n + min k n) * (bits b + bits n + 1))
  | _ => 0

/-- `pool-witness x n l k a b u v d`: `d · (b·v - a·v + a·u) ^ n · v ^ k` against
`(b·v) ^ n · u ^ k`. -/
def poolWitnessWidth : List Nat → Nat
  | [_x, n, l, k, _a, b, u, v, d] =>
    max (popWidth l) (bits d + n * (bits b + bits u + bits v + 2) + k * (bits u + bits v))
  | _ => 0

/-- The width bound of each registered check, by its command-line name. -/
def widths : List (String × (List Nat → Nat)) :=
  [("mlp-exact", mlpWidth), ("pool", poolWidth), ("pool-witness", poolWitnessWidth)]

/-- `none` if the request fits the budget, otherwise why it is refused. -/
def refusal (cli : String) (args : List Nat) : Option String :=
  match widths.lookup cli with
  | none => some s!"{cli} has no evaluation budget (Checks.Budget.widths)"
  | some w =>
    if w args ≤ limit then none
    else some s!"{cli}: the request could build numbers wider than 2^32 bits; refused unevaluated"

end OpenTheory.Checks.Budget
