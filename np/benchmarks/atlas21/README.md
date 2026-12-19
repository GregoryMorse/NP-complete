# Atlas 2.1 matching discovery

The [2021 perfect-matching input](https://benchmark-database.de/file/912b89dd471295d3c72c66d0192dff72)
`randomG-B-Mix-n18-d05.cnf.xz` has a bipartite obstruction. Its hidden
constraints are at-most-one exclusions encoded by binary implication
paths. Five Linux runs produced **the same 395,727-byte LRAT proof**.
Median time was **7.84 ms to solve and 9.64 ms to check**. A Windows
build produced identical proof bytes and accepted the Linux proof.

This is a retired-case result. All six [earlier 60-second solver
arms](../atlas20/panel/RESULTS.md) timed out on this input. The [new
comparison](replay.json) measures standalone frontends, with no CDCL
fallback. No new blind sample was used.

## RR160. What changed on the public case

The CNF declares 511 variables, of which 340 occur. Its 1,117 clauses
comprise 37 positive choice rows of widths 5 through 13 and 1,080 binary
clauses. The 171 edge literals each occur in two choice rows. Coloring
this incidence graph recovers 19 demands and 18 slots. The choice rows
alone establish the demands. At most one demand can use each slot.

An [independent breadth-first audit](inspect_panel.py) enumerates all
slot pairs. Of 775 exclusions, only 303 occur literally. The remaining
472 have shortest paths of 2 through 12 binary clauses, consuming
1,803 hint IDs in total. The [census](census.json) includes the full
distance distribution on both sides. The 458 missing demand-side
exclusions need no proof. Only the slots require uniqueness.

The [normalizer](../../native_sat/implications.hpp) builds both directed
arcs of each binary clause. A path from `x` to `-y` supplies ordered
hints for one RUP addition `(-x OR -y)`. The matching search finds a
deficient set first, so it only has to recover the exclusions between
its occupied cells. The [sparse compiler](../../native_sat/hall.cpp)
then eliminates the rectangle. This yields 472 prefix additions and
7,926 contraction additions, with 809 fresh cell variables. The full
8,398 additions replay against the original CNF.

### Controlled replay

| Frontend | Status on 912b89dd | Median solve ms | Verified frontend hits on 17 |
|---|---|---:|---:|
| Frozen 2.0 | UNKNOWN | 3.38 | 1 |
| 2.1 with `--no-discovery` | UNKNOWN | 3.07 | 1 |
| 2.1 | UNSAT | 7.84 | 2 |

The frozen executable and checker match [the earlier pins](../atlas20/panel/freeze.json).
The [driver](measure.py) rotates arm order, running each arm five times
on the target and once on each other case, for 63 invocations. Each
uses one CPU, a 2 GB address-space limit, 10 s solve timeout and 30 s
independent check timeout. Times include process startup. All three
arms retained the same 284,117-byte component-Hall proof on `116bae11`.
On the other 15 inputs they returned UNKNOWN with empty proof files.
Their aggregate miss times were 1.120, 1.124 and 1.121 seconds in
table order. One sample per miss cannot resolve small overheads.

### Certified normalization and scope

The automatic pass runs after earlier Hall passes miss. It propagates
root units and produces shortened clauses with explicit reasons. If
direct incidence fails it also tries signed representatives of strongly
connected components. Each replacement only needs a forward implication
from the old literal to its representative. A candidate proof prefix is
checked by ordered unit replay before the consumer writes any proof.
The original clause IDs remain valid. A rejected candidate leaves the
output empty for the next solver.

The same reasons support [modular counting](../../native_sat/modular.cpp)
on hyperedges. The constructed five-demand test covers triples with
sequential counters. It derives 45 distinct missing exclusions before
applying the modulus-three proof. The public matching case needed no
units or signed substitutions. The tests exercise those mechanisms on
separate guarded and relabeled controls.

This first shared layer handles signed binary implications, including
those introduced by propagation. It does not generally reconstruct
arbitrary gates, totalizers or weighted inequalities. The matching
recognizer needs a coherent two-incidence graph after normalization.
It can miss a graph mixed with unrelated nonbinary clauses. An explicit
two-literal row is oriented only when it has a complementary binary and
a known incident edge. The topology pass screens at 32,000 variables,
100,000 clauses and width 128, with 256 recovered vertices and a bounded
implication search. The CLI flags `--no-discovery`, `--no-hall` and
`--no-tables` each bypass this pass.

## RR161. Odd-component boundary clauses

The separate [blossom search](../../native_sat/barrier.hpp) proposes a
vertex cut from alternating forests. [Discovery](../../native_sat/discovery.cpp)
recomputes components in the original incidence graph after removing
the cut. It requires at least `k+1` odd components for a cut of size
`k`. It selects that many components and checks all required exclusions.
The proposer is bounded to 96 vertices and a cut of at most 32.

For each selected component, negate its boundary disjunction. Every
vertex must then choose an internal edge. Each such edge contributes
twice. The [modulus-two sweep](../../native_sat/modular.cpp) closes
the contradiction on an odd number of rows. Only the final row-cover
and component clauses acquire boundary literals. Internal transitions
stay unconditional. A singleton reuses its original demand.

For a nonempty cut, group boundary edges by their incident cut vertex.
Several edges to the same vertex share one disjunction. An empty group
gets a fresh false cell. Cross-component exclusions at each cut vertex
prove the cell mutexes. The [shared dense Hall
compiler](../../native_sat/dense_hall.cpp) now has one row for each of
the `k+1` components and just `k` slots. For an empty cut the sweep
itself produces the empty clause.

### Exact proof costs

For a nonsingleton component with `n` vertices, `m` internal edges and
sum `D` of the absolute endpoint-index differences in sweep order, the
sweep emits **`8n + 3 + 12m + 16D`** additions. Each edge of span `d`
uses eight prefix clauses, `8d` rotation clauses and `8(d+1)-4` local
steps. Initialization costs `7n+2` and closing costs `n+1`.
Singletons contribute zero sweep steps.

For `k>0`, let `b_i` be the number of boundary edges in selected
component `i`, indexed from zero. The grouping and Hall tail together
cost **`(25k³ - 9k² - 4k)/6 + (k+1)² + sum_i (i+1)b_i`** additions.
Add the normalization prefix and the selected component sweeps to get
the whole proof. The examples below use direct pair exclusions.

| Constructed graph | Cut size | Selected odd components | Sweep additions | Total additions |
|---|---:|---:|---:|---:|
| Three triangles joined to one common vertex | 1 | 2 | 254 | 269 |
| Four triangles joined to two common vertices | 2 | 3 | 381 | 452 |

[Lean](../../formal/NPFormal/MatchingDiscovery.lean) proves conditional
path, row and obstruction rules, derives the cost identities from the
step model and checks both examples. It does not verify the C++ search,
the parser or serialized LRAT. The [graph audit](check_barrier.cpp)
separately compared the proposed obstruction with exact recursive
matching on 33,868 labeled simple graphs of orders zero through six
and 20,000 deterministic samples of orders seven through fourteen.
It found no disagreements. Of these, 9,006 and 14,414 respectively
had no perfect matching, including 6,480 and 7,778 with nonempty
proposed barriers. This checks graph discovery only. The [native
tests](../../tests/test_native_discovery.py) independently replay
LRAT and DRAT for constructed CNFs, including sparse boundaries,
signed shuffles, counter encodings and a zero-size cut. They also
exercise satisfiable repairs and a damaged certificate.

No public instance in this replay needed the odd-component compiler.

## Other discovery diagnostics

The original adaptive symmetry compiler indexed every retired input.
**Zero of 17 rewrites** completed. The two Rubik's Cube cases exhausted
the individualization search budget. A miss says nothing definitive
about the existence of automorphisms.

The [offline normalization study](normalize.json) applies root
propagation followed by one signed equivalence quotient. Its
[diagnostic](normalize.py) counts deduplicated clauses of widths 3
through 64 with all explicit pair exclusions. The native matching
screen is tighter and runs separately.

| Input | Unit-fixed variables | Additional aliases | Explicit EO before | Explicit EO after |
|---|---:|---:|---:|---:|
| Rubik's Cube 446faa67 | 408 | 24 | 119 | 95 |
| Rubik's Cube 047c92e7 | 416 | 28 | 119 | 91 |
| Autocorrelation ceb4b1db | 4,935 | 0 | 0 | 0 |
| Autocorrelation aad5bbe8 | 1,541 | 0 | 0 | 0 |

Neither pair yielded a complete ternary parity table under this test.
Counting explicit exact-one rows alone does not establish a matching
obstruction. Further work on the Cube cases should first test whether
the remaining rows share conditional exclusions across layers.

## Reproduction

Audit the archived results offline with the first command. Run the
remaining commands from the repository root to reproduce a certificate.

```sh
python -B -m unittest np.benchmarks.atlas21.test_evidence
python -B -m np.native_sat.build --frontend-only
python -B -m np.native_sat.build --dependencies-only --fetch
python -B -m unittest np.tests.test_native_discovery
python -B -m np.native_sat.route input.cnf --backend none --front-ms 1000 --proof-prefix answer
cd np/formal
lake build NPFormal.MatchingDiscovery
```

For the public certificate, decompress the file linked above to
`input.cnf` and compare the input digest with [inputs.json](../atlas20/panel/inputs.json).
The output proof digest is in [replay.json](replay.json).

For a Linux replication use the GCC 11.5 compiler wrappers and
`SOURCE_DATE_EPOCH` in [build_long.sh](../atlas13/build_long.sh).
Build the standalone frontend from `69d9875` and save it under
`old/bin/atlas-front`. Build the current tools as above and run
`python3 -B -m np.native_sat.rewrite.build`. Use a scratch directory
with the 17 original CNFs from the input lock named
`cases/<gbd>.cnf`. Each runner verifies the input digests before use.
The following commands write fresh records in the working directory.
Use an available CPU in place of 36.

```sh
ulimit -v 1953125
"$CXX" -std=c++17 -Wall -Wextra -Wpedantic -O2 np/benchmarks/atlas21/check_barrier.cpp -o check-barrier
taskset -c 36 python3 -B -m np.benchmarks.atlas21.inspect_panel
taskset -c 36 python3 -B -m np.benchmarks.atlas21.normalize
taskset -c 36 python3 -B -m np.benchmarks.atlas21.measure
```
