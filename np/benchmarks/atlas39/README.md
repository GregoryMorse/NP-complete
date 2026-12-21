# Atlas 3.4 conditional clique partitions

The [frontend](../../native_sat/prefix_ranks.cpp) now refutes TC-256
at 64 and ET-256 at 55, two of the [study 38 misses](../atlas38/README.md).
The verified count on nine retired independent-set formulas rose from
**3/9 to 5/9**. Across the six UNSAT inputs that is 3/6 to 5/6. The
three SAT inputs remain unresolved by both frontends. ZC-512 at 67
also remains unresolved. [Study 40](../atlas40/README.md) measures
transfer to 32 new synthetic graphs with the same counter encoding.

## Branch search before proof development

The [offline driver](measure.py) checks the source hashes and
reconstructs the exact counter and edge multiset. The [native probe](probe.cpp)
branches on a maximum-degree live vertex. Selecting it deletes its closed
neighborhood and consumes one slot. Rejecting it deletes only that vertex.
The alternative clique rule processes the other members of its greedy
clique in sequence on the negative branch. It records binary nodes, so
the last negative path includes the case where the entire clique is absent.
A leaf contains a minimum-residual-degree greedy clique partition.
This is a bounded independent-set search inspired by clique coloring
bounds. It does not reproduce a particular published solver.

| Graph and requested size | Whole graph, vertex | Whole graph, clique | Components, vertex | Components, clique | Certified maximum |
|---|---:|---:|---:|---:|---:|
| TC-256, 64 | cap | 14,742 | 110 | 91 | 63 |
| ET-256, 55 | cap | cap | 1,335 | 1,168 | 50 |
| ZC-512, 67 | cap | cap | connected | connected | open here |

Entries count **leaves of the retained certificates**, summed across
components. They are upper bounds for these particular constructions,
with no minimality claim. Whole-graph runs seek a bound below the
threshold. Component runs seek the exact maximum of each part using
independent-set witnesses and branching upper bounds. The cap was
100,000 visited nodes per run. A capped [record](probe.json) retains
its initial one-leaf upper bound and the best completed lower bound.
It has no completed refutation. Its prune counter includes abandoned
work. The [independent verifier](probe.py) reconstructs the active set on
both branches, checks every leaf for coverage and all edges, and checks
the independent sets against the original graph. The compact records
store counts. Re-running the probe regenerates the full preorder trees.

TC and ET each have nine components of orders 1, 8, 28, 56, 70, 56,
28, 8, 1. Their certified maxima by component are respectively

```
TC   1  3  7  13  15  13  7  3  1    sum 63
ET   1  2  6  10  12  10  6  2  1    sum 50
```

## RR189. Why two leaves cannot suffice

The [integer check](lower.py) reuses the nonnegative weights in
[study 36](../atlas36/audit.json) and [study 38](../atlas38/bounds.json).
For each original component C, compute the maximum weight B of its
maximal cliques. Any residual clique has weight at most B. After
deleting D, sum the ceilings of weight(C minus D) divided by B across
components. No clique can span two components. This gives a valid
lower bound on the number of residual cliques for each pivot.

A two-leaf proof would require at most k-1 cliques on the negative
branch and k-2 on the positive branch. The [exhaustive pivot audit](lower.json)
classifies each vertex by the first side that fails.

| Graph | Root clique lower bound | Negative side blocked | Positive side blocked after passing negative test | Minimum depth implied |
|---|---:|---:|---:|---:|
| TC | 64 | 210 | 46 | 2 |
| ET | 59 | 256 | 0 | 5 |
| ZC | 69 | 512 | 0 | 3 |

For TC, the original weights alone block 254 pivots. On the positive
residuals of vertices 44 and 213, the extra integer weights on the
central component have total 43 and maximum clique weight 3, requiring
15 cliques there. The other components require 48. This rules out
62 slots. The two indexed witnesses are reflections of one another
and are checked separately. Linear programming helped find weights.
Only integer comparisons are needed to replay them.

Deleting one vertex reduces the minimum clique partition size by at
most one, since a singleton restores the vertex. Following only negative
branches thus gives a depth lower bound of the root lower bound minus
k-1. Combined with the pivot checks, this gives at least 3, 6 and 4
leaves respectively for binary vertex splits with static clique leaves.
These limits apply to that proof class. They do not bound unrestricted
LRAT, fractional relaxations or methods with additional inference.

## RR190. One rank proof for a forest of decisions

The frontend first tries RR188's static partition. If that fails,
[search](../../native_sat/rank_tree.hpp) tries to reduce the sum of the
component capacities to at most k-1. It spends progressively larger
budgets across components, giving up after 6,000 visits. The proof
compiler checks the trees independently before committing any output.
It rejects components larger than 96 vertices on this branch path.
The earlier static pass retains its previous limits.

The [join](../../native_sat/rank_slots.hpp) assigns literals to pairs
of vertices and slots. It proves two facts at each node.

1. Selecting vertex i forces at least one of its slot literals.
2. Within each slot, the literals for different vertices exclude each
   other.

At a leaf the literals are the original signed input controls, and
every slot is a verified clique. At an internal pivot v, the positive
child has one fewer slot. Reserve that last slot for v. Align the
negative child's slots by common membership. Alignment affects size
only. A missing occupant is false. An identical wire on both sides
is reused. Otherwise use a fresh ITE wire controlled by v.

The definition's forward clauses have a fresh pivot, and each reverse
clause has tautological RAT resolvents. The compiler lifts each child
mutex under the pivot and resolves away the guard. If a positive
branch removes a neighbor, its original exclusion with v supplies
that guard. The two child demands similarly give an unconditional
demand. Summing components uses disjoint slot indices. Only the
root wires are needed to transfer selected ranks to the shared flags.
This yields one RR187 induction and **one RR145 Hall tail per CNF**.
No search tree, graph fact or optimization result is a trusted LRAT
premise.

With p = h+1 for h slots, let J be join additions, R the number
of root vertex-slot pairs, and W the live rank writes. The total is

```
J + W + pR + h²p/2 + (hp+p+h) + 2k(n-k+1) + 2p + H(h)
H(h) = (11h³ - 6h² - 2h) / 3
```

| Case | h | Leaves | J | R | W | H(h) | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| TC | 63 | 91 | 103,666 | 658 | 33,904 | 908,859 | 1,244,540 |
| ET | 54 | 155 | 201,886 | 950 | 43,507 | 571,500 | 974,742 |

ET stops at 54 since that suffices to refute 55. The 1,168-leaf
offline proof establishes the stronger maximum of 50. W is recovered
from the exact count identity and the other recorded fields.
[BranchSlots.lean](../../formal/NPFormal/BranchSlots.lean) proves
the leaf, split and sum semantics, conditional exclusion, transfer
to the rank obstruction and the static schedule specialization.
It evaluates the two totals for the supplied costs. It does not
verify the native parser, search heuristic or LRAT emitter.

Other branch safeguards include 2,000 leaves, 500,000 units of
slot-merge work, 16 million units of estimated variable-length
hint work and the existing two-million-addition limit. A dry run
checks the routing before the frontend can request proof completion.
A miss or timeout yields no result and no prefix for CDCL.

## Timed public comparison

Native release `d5a2c46` ran against `6032ac1` with the same controller
and checker as study 38. [The runner](regression.py) used one CPU,
a 3,500,000 KiB address-space cap and randomized case and arm order.
The 100 ms base screen and 1,000 ms total proof deadline were unchanged.
Each median below uses three timed trials. The separate ready sample
measures launch through the first flushed commitment line.

| GBD | Ready ms | Median solve ms | Median lrat-check s | LRAT bytes |
|---|---:|---:|---:|---:|
| 46d75199 | 36.21 | 223.01 | 1.197 | 93,790,002 |
| a6ed647f | 41.61 | 217.37 | 1.072 | 85,960,281 |

All three repeats gave +2 / -0. The three common solves retained
identical proof hashes. Disabling proof completion on the three
targets lost all six new timed decisions. The ZC screen timed out
with or without the extension. The separate eight-second diagnostic
returned unknown with zero proof bytes. No unproductive grant was
observed. These are [63 frontend trials](regression.json), with no
CDCL fallback, plus seven layout checks each with a timed and a
direct run. Four independently signed, shuffled TC and ET inputs
all signaled within 60 ms and closed with unchanged addition counts.
Every emitted proof passed lrat-check. The [strict checker](../atlas33/strict.py)
replayed nine distinct proofs totaling 10,696,633 additions.

## Reproduction

Follow [study 37](../atlas37/README.md#reproduction) to build the
two binaries with GCC 11.5 and path normalization, saving 3.3 as
`prior-front` in the working directory. Use Python 3.12.7 and the pinned
checker. The regression runner fetches the nine locked public inputs
from [study 35](../atlas35/inputs1.json) and [study 38](../atlas38/inputs.json)
if absent. The offline probe requires those inputs in cache. It was
frozen at `ebd2795` and run before the proof compiler was built.
In a fresh working directory on a machine with CPU 36 free, run

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
ulimit -v 3500000
g++ -std=c++17 -Wall -Wextra -Wpedantic -O3 -I np/native_sat np/benchmarks/atlas39/probe.cpp -o probe
nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas39.regression
nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas39.measure ./probe
python3 -B -m np.benchmarks.atlas39.lower
python3 -B -m unittest np.benchmarks.atlas39.test_evidence np.tests.test_native_prefix
(cd np/formal && lake build NPFormal.BranchSlots)
```

Only the JSON records and regeneration code are archived. The full
branch trees, cached public CNFs and emitted LRAT traces are temporary.
