# A five-edge running OR for SAT to 3-coloring

A Boolean literal uses colors **0, 1**. Give the running OR a different
encoding, **1, 2** for false and true. Each update then takes **one helper,
one output and five edges**. Even a gadget allowed any finite number of
helpers needs at least five edges for this interface. The construction also
gives a unique extension on every legal input.

For the single clause `(x₁ ∨ x₂ ∨ x₃)` we can enumerate the entire target.

| Target | Vertices | Distinct edges | Colorings | Divisor |
|---|---:|---:|---:|---:|
| Existing precoloring compiler | 14 | 24 | 7 | 1 |
| Shifted precoloring or list coloring | 10 | 14 | 7 | 1 |
| Shifted with one free color | 11 | 14 | 21 | 3 |
| Triangle with normalized labels | 10 | 17 | 7 | 1 |
| Triangle with ordinary labels | 10 | 17 | 42 | 6 |

The [Python construction](routes.py) is opt-in. The existing registered
compiler and its same-alphabet proofs remain available. No priority claim
is made for the gadget or proof.

## One update

Given the previous state `s`, the incoming literal `x` and the pin of color
zero, create helper `h` and output `t`. Connect the triangle `x,h,t` and
add edges `s–h` and `0–t`. All colors are allowed on the two fresh vertices
before these edges are applied.

| s | x | h | t |
|---:|---:|---:|---:|
| 1 | 0 | 2 | 1 |
| 1 | 1 | 0 | 2 |
| 2 | 0 | 1 | 2 |
| 2 | 1 | 0 | 2 |

When the literal is false, the helper must take the other nonzero color
and the output copies the state. When the literal is true, the output is
forced to 2 and the helper to 0.

For a nonempty clause `(a,b,…,z)`, start at pin 1, fold the updates over
all literals **after** the first and add one edge from the final state to
the Boolean port for `¬a`. The two endpoints agree only when the tail is
false and `a` is false. This also handles a unit clause with zero updates.
A width-k clause uses `2(k−1)` private vertices and requests `5(k−1)+1`
edges, plus its share of the variable and palette costs.

## Why four edges cannot work

Fix three distinct pins. The competitor gets the two input ports, an
unrestricted output and any number of initially unrestricted helpers.
For every legal pair of inputs, some coloring must extend the right
output, and no coloring may extend either wrong output. This condition
allows multiple extensions. It also requires that the gadget itself
exclude output color zero.

Choose any legal helper words G and J for `(s,x,t) = (1,0,1)` and
`(1,1,2)`. Charge the following invalid words to the edges they violate.

| s,x,t | Helper word | Weight |
|---|---|---:|
| 2,0,1 | G | 2 |
| 1,0,2 | J | 2 |
| 1,0,2 | G | 2 |
| 1,0,0 | G | 1 |
| 1,1,1 | All zero | 1 |
| 1,1,0 | J with 0 and 2 swapped | 1 |

Every word must violate at least one edge. An edge satisfied by both
chosen legal words can receive at most two units of weight. To check this,
classify each helper by its pair of colors in G and J. There are nine
such types and six fixed roles, regardless of the graph size. Lean checks
all endpoint types and sums the resulting inequality over the edges.
Thus `2|E| ≥ 9` and at least five edges are necessary.

Changing just the previous state, input or output in a suitable legal
word also forces an edge from each of those roles to some helper. With
one helper its color is forced. This proves both the vertex lower bound
and uniqueness at the minimum. Independently, the Python test examines
all 2,048 subsets of the eleven possible edges incident to one helper or
the output. Exactly one satisfies the relation. Edges between supplied
ports alone must already hold on every input and can be dropped.

[Weighted proof](ShiftBounds.lean) · [Helper necessity, uniqueness and construction](ShiftCapacity.lean) · [Independent enumeration](../../tests/test_color_path.py)

## Size and counting formulas

Assume no empty clause. Write n for the number of declared variables,
m for the number of clauses, L for total literal occurrences and
`g = L − m`. Negate the first sign in each clause to obtain the port
requests. Let r count variables requested with **both** signs in these
new rows. One Boolean vertex per variable is adjacent to pin 2. Store
the complement of a variable on that vertex when only its negative
sign is requested. Only the r mixed variables need a second vertex,
adjacent to the first and to pin 2. Unused variables stay free.

- The number of used pins is `f = [n>0] + [m>0] + [g>0]` for pins 2, 1 and 0.
- The number of non-palette vertices is `P = n + r + 2g`.
- The construction requests `Q = n + 2r + 5g + m` edges before the triangle.
- The number of distinct edges before the triangle is `E = Q − (U−D) − A`.
  Here U counts unit clauses, D counts distinct signed units and A counts
  nonunit clauses whose last literal is the negation of the first. Repeated
  unit checks coincide. Each of the A final checks repeats the last
  input-to-output edge. Every other update has its own fresh endpoints.

| Representation | Vertices V | Edges | Fixed | Witnesses per assignment |
|---|---:|---:|---:|---:|
| Precolored or lists | P+f | E | f | 1 |
| With a spare vertex | P+f+1 | E | f | 3 |
| Normalized triangle | P+3 | E+3 | 0 | 1 |
| Labeled triangle | P+3 | E+3 | 0 | 6 |

Each witness uses 2V bits. In lists the f pins use singleton lists and
the other vertices have all three colors, for `3V−2f` entries. The spare
vertex stores a free color. The first three vertices of a triangle record
a permutation of the colors. Normalizing this permutation gives the
unique representative. Only labeled targets require division by six.

The empty formula on zero variables yields an empty pinned graph, one
isolated vertex in the spare variant, or a triangle in the two triangle
variants. If **any clause is empty**, the pinned graph is a single edge
with both endpoints fixed to zero, also for the factor-three case. The
triangle variants use a four-clique. Every count is zero. This explicit
contradiction shortcut has no layout optimality claim.

[Clause induction](ShiftTape.lean) · [Optimal sign choice](ShiftSigns.lean) · [Witness maps](ShiftCompiler.lean) · [Sizes](ShiftSizes.lean)

## Scope of the layout minimum

The [aggregate theorem](ShiftMinimum.lean) fixes the incoming bijection,
clause and literal order, initial pin, final comparison, pin policy and
one physical input per variable with shared complements. Competitors may
choose the orientation of each variable independently. Each update uses
a private block with a fresh output and any helper count. Even the first
block must be reusable for both previous states. The bounds apply to
vertices and **edge requests before duplicate removal**. The formula for
distinct edges is checked by Python. The theorem leaves open specialized
first or last blocks, sharing between updates, different orders and
global minima for simple graphs.

Decision and exact counting attain the same minima. For two lifts of
one assignment with the pins fixed, either a spare vertex differs or
some block has two legal helper words. Such a block needs at least two
helpers. One isolated vertex attains the resulting extra vertex bound
with no extra edges and divisor three. This is a separate strict-count
comparison. For a labeled triangle all six permutations already exist.

The [verification record](../../results/color-path-lean.json) covers 56 direct
profiles with 354 satisfying assignments, eight unsatisfiable profiles and
3,894 target words. For the 96 pinned/list and 97 labeled ranked routes,
the incoming bijection is held fixed. The 1,158 positive and negative
inventories include 194 normalized companions for the labeled routes.
The corresponding raw labeled relations receive decision and division
claims only.

A separate [regression test](../../tests/test_color_path_context.py)
enumerates all 256 subsets of the eight signed ternary clauses on three
variables. Each clause excludes a different word, so a subset of size j
must leave exactly 8−j assignments. Across eight representations and
counting modes per subset, the 2,048 inventories contain 22,528 colorings.

## Reproduce

From the repository root, use `python -X utf8 -Bum np.research.color_path.verify`
for Lean and witness replay. Run `python -X utf8 -Bum unittest np.tests.test_color_path np.tests.test_color_path_context`
for the Python checks with a current verification record.

```python
from np.model import CNF
from np.research.color_path import routes

p = CNF(3, ((1, 2, 3),))
exact = routes.build(p)
labeled = routes.build(p, "3-coloring", contract="strict_division")
normalized = routes.build(p, "normalized-3-coloring")
```

## Related work

[Barbanchon](https://www.dil.univ-mrs.fr/~regis/papers/report-and-article.greyc-2003-and-tcs-2004.on-unique-3-colorability-and-linear-parsimonious-reductions-in-the-plane.pdf)
studies parsimonious reductions and uniqueness in planar 3-colorability.
[Doerner's circuit construction](https://jackdoerner.net/exposition/2026/05/CSAT2G3C/)
uses one color convention for Boolean wires and reports an exhaustive
search for a three-helper OR. Our [earlier Boolean-port lower bound](../color_tables/PaletteHelperBound.lean)
also assumes the same alphabet on all three ports. The shift of the
accumulator is what makes a one-helper update possible here.
