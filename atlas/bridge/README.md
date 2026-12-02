# atlas/bridge/

The bridge connects real tasks to regions of the assumption space
([docs/atlas.md](../../docs/atlas.md)). A theorem card says what holds on a region; a bridge card
says how to decide, from queries to a task, that the task lies near that region, and what survives
the move from the region to its neighbourhood. Lean: `formal/core/Assumptions/Near.lean` (one
distance per axis) and `formal/core/Bridge/` (checks, tester, local-to-global, transfer).

The cards compose in one pipeline:

1. **local-to-global** (`kind = "local-to-global"`): a local check for a primitive and a proved
   bound `distToSet P f R ≤ c · rej Q check f` (`OpenTheory.Bridge.LocalToGlobal`).
2. **tester** (`kind = "tester"`): the generic concentration step. With any local-to-global card,
   `OpenTheory.Bridge.locate` gives: accept ⇒ the task is in `Near (c (τ + t)) R`, except with
   probability `exp (-2 m t²)`.
3. **transfer** (`kind = "transfer"`): a theorem on `R` becomes a theorem on `Near ε R`, at a stated
   price in `ε`.

A **distance** card (`kind = "distance"`) fixes the neighbourhoods of one axis. A **limit** card
(`kind = "limit"`) is a proved no-go result saying a region cannot be located from data.

## bridge/&lt;id&gt;.md

Ids start with `bridge-` and are unique across the atlas. Same layout as the other cards: a TOML
header between `+++` lines, a `#` title, a short text.

```toml
id = "bridge-linearity"
kind = "local-to-global"     # distance | local-to-global | tester | transfer | limit
axis = "task"                # the axis whose region is located (task | population | sampling | architecture)
access = "queries"           # samples | queries; required on local-to-global, tester and limit with non-empty primitives
primitives = ["add-hom"]     # atlas primitive ids of the region R (atlas/assumptions/<axis>/)
against = []                 # limit | tester: primitive ids of the alternative (may be empty)
downward = true              # limit only: obstruction holds for every subregion (primitives implying one of `primitives`)
check = "OpenTheory.Bridge.linearityCheck"        # local-to-global: the local check
query = "(x, y) uniform on V × V"                 # local-to-global: the query law Q
population = "uniform on V"                       # the population P of the distance
constant = "1"               # local-to-global: c; transfer: the price (e.g. "B ε")
hypotheses = ["V finite abelian, x + x = 0"]      # side conditions, in words
status = "proved"            # proved | open (check only, no constant in Lean) | published
lean = ["OpenTheory.Bridge.linearity_localToGlobal", "OpenTheory.Bridge.locate_linearity"]
blueprint = "thm:bridge-linearity"                # optional
references = []
```

`access` records how the task or data law is accessed: `samples` (passive labelled examples
`(x, f x)` drawn from the population) or `queries` (membership queries at inputs chosen by the
tester). It is required on `local-to-global`, `tester` and `limit` cards with non-empty
`primitives`, and optional otherwise. Queries simulate samples whenever the tester can draw inputs
from the population: testable from `samples` implies testable from `queries`, and untestable from
`queries` implies untestable from `samples`. `against` is allowed on both `limit` and `tester`
cards to name the alternative primitives.

Fields that do not apply to a kind are omitted. A local-to-global card with `status = "open"` has
a local check and its completeness in Lean but no proved constant; these are the gaps of the
bridge, as empty pillars are the gaps of the theorem space.
