# Minimum independent coloring edge tables

The List 3-Coloring and Precoloring Extension adapters map to Binary CSP.
An unfixed vertex in Precoloring Extension has the full palette
$\{0,1,2\}$, and a fixed vertex has its singleton palette. The compact
adapter keeps all variables and their exact palette declarations.
For each edge $e=\{u,v\}$, let $d_v=|D_v|$ and
$R_e=d_u d_v-|D_u\cap D_v|$. For each emitted scope $S_e$, retain exactly
$R_e$ rows. Vacuous edges emit nothing.

| Endpoint palettes | Emitted scope |
|---|---|
| Empty intersection, including an empty palette | No table |
| Same singleton at both endpoints | Empty scope with zero rows |
| Exactly one singleton and a nonempty intersection | The other endpoint |
| Both palettes have at least two labels and intersect | Both endpoints |

Let $E'$ be the edges with nonempty intersection and $J$ be the variable
ID width. A label field $b_v$ is the smallest positive unsigned width
covering $D_v$, with one bit for an empty domain. The CSP keeps $n$
variables and their domain entries, sizes, and value widths. It emits
$|E'|$ tables, maximum arity $\max_{e\in E'}|S_e|$ with default zero,
$\sum_{e\in E'} R_e$ rows, $\sum_{e\in E'} |S_e|$ scope entries, and
$\sum_{e\in E'} |S_e|R_e$ tuple entries. Its table bit payload is
$\sum_{e\in E'}(J|S_e|+R_e\sum_{v\in S_e} b_v)$. Domain payload and
witness width remain $\sum_v d_v b_v$ and $\sum_v b_v$.

Lean proves simultaneous minima for these table dimensions among all
conjunctions of positive tables preserving **each edge predicate** on its
original pair of palettes. For an overlapping pair, some table must
exclude the matching color at both endpoints. That table must retain
all the columns and projected tuples shown above. When both palettes
vary, every unary projection is full, so a table with both columns is
necessary. This bound allows zero-, one- and two-column tables. It leaves
cross-edge simplification, palette changes, auxiliary variables and
other witness codecs as separate classes.

The compact adapters preserve the complete labeled witnesses. The
registered adapters retain the original table layout. The audit checks
48 typed compositions of those registered adapters and all 4,782
small profiles through three vertices, including empty palettes and
conflicting precolors. [Compact adapters](research/color_tables/compact.py)
· [Lean and Python audit](results/color-table-routes-lean.json).
