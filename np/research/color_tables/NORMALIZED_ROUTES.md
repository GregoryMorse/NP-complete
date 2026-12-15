# From normalized coloring to 99 registered programs

A normalized coloring uses a restricted-growth word. The first occupied
color is 0, the next previously unseen color is 1, and so on. Two colorings
that differ only by a permutation of the palette have the same word. A
graph with no vertices has one word, the empty word.

[The generator](normalized_routes.py) selects the registered paths starting
at normalized graph coloring and normalized three-coloring. It checks the
primitive identifiers, options and counting contracts against the registry.
The [two frontends](NormalizedColorCNF.lean) produce width-three CNF. The
suffixes use the existing typed primitives for each target.

| Number of paths | Lean witness type at the target | Count recovery |
|---:|---|---|
| 91 | Source witnesses | Identity |
| 4 | Source witnesses × Fin 2 | Divide by 2 |
| 4 | Source witnesses × Fin 6 | Divide by 6 |

The [shared theorem](NormalizedRouteProbes.lean) proves both multiplication
and recovery for complete finite enumerations. In a scaled path the factor
is inserted at the actual tagged step, including when a later exact step
follows it. The generator emits four declarations per path for the typed
composition, its product of factors, the witness equivalence and the count
theorem. The [audit](../../results/normalized-color-routes-lean.json) records
the program digest, individual factor traces and axiom dependencies.

## Execution evidence

Run `python -X utf8 -B -m np.research.color_tables.verify_normalized_routes`
from the repository root with the pinned Lean library already checked.
The [verifier](verify_normalized_routes.py) rebuilds the focused dependency
closure and compares Lean round trips with independently enumerated Python
source words. It separately checks Python encodings, target validity,
disjoint orbits, decoding and count recovery.

The empty graph and the uncolorable four-clique cover both outcomes
on all 99 paths. Outside the 16 large tour layouts, two isolated vertices
give exactly the words 00 and 01. The replay covers 281 route inputs,
265 source words and 337 target lifts. Every scaled route has a positive
case with a strict increase. The Python check enumerates the complete
target witness set in 194 small cases. For the other cases it checks
the constructed lifts and their inverses. The two runtimes compare
restored words and tags, without requiring identical intermediate
representations.

These programs all have normalized sources. They are separate from
the 2,500 questions about original witness conventions. See the
[closure ledger](../../K50_CLOSURE.md) for additional obligations.
